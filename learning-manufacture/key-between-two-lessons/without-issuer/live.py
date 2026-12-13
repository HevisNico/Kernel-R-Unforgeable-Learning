"""Six local Linux processes and anonymous addition as a model of observation.

This is an honest-run experiment. The operating system, process isolation and
the boundary around individual writes are assumptions. No physical certification.
"""
import multiprocessing as mp
import os
import sys
from hmac import compare_digest

from model import (BITS, LINKS, N, NODES, add, collect, counter_word, derive, edge,
                   lab_row, observe, pack, recover, row, tag, interval)
from pulses import crossed_bits

WIDTH = 16
ROUNDS = 20
WORDS = WIDTH * ROUNDS
TIMEOUT = 60


def peers(i):
    return [j for j in NODES if j != i]


def receive(channel, n):
    if not channel.poll(TIMEOUT):
        raise TimeoutError("public round timed out")
    packet = channel.recv_bytes()
    if len(packet) != n:
        raise ValueError("unexpected public packet length")
    return packet


def submit(channel, word):
    channel.send_bytes(word)
    board = receive(channel, len(NODES)*len(word))
    return [board[j*len(word):(j+1)*len(word)] for j in NODES]


class LocalBits:
    """Optional known-bias stress model. Fixed batches, no shared PRNG seed."""

    def __init__(self, i, mode):
        self.mode = mode
        self.level = 64 if i % 2 == 0 else 192
        self.buffer = []
        self.generated = 0
        if mode == "crossed":
            size = 256 + len(peers(i))*WORDS*N
            self.crossed = iter(crossed_bits(os.urandom, size))

    def draw(self, n):
        if self.mode == "crossed":
            return sum(next(self.crossed) << j for j in range(n))
        if self.mode == "local":
            return int.from_bytes(os.urandom((n+7)//8), "big") & ((1 << n)-1)
        while len(self.buffer) < n:
            if self.generated >= 512:
                raise RuntimeError("local extraction budget exhausted")
            trials = [int(x < self.level) for x in os.urandom(2048)]
            self.buffer.extend(interval.select_pairs(trials)[1])
            self.generated += 1
        value = sum(x << j for j, x in enumerate(self.buffer[:n]))
        del self.buffer[:n]
        return value


def endpoint(i, counters, release, sync, channels, mode):
    for j, (parent, child) in enumerate(channels):
        parent.close()
        if j != i:
            child.close()
    ch = channels[i][1]
    near = peers(i)
    for pair, fds in counters.items():
        if i not in pair:
            for a, b in fds:
                os.close(a)
                os.close(b)
    if not release.wait(TIMEOUT):
        raise TimeoutError("start barrier failed")
    # Local randomness enters here, after the parent has closed every counter.
    source = LocalBits(i, mode)
    q = source.draw(256).to_bytes(32, "big")
    raw = {j: [] for j in near}
    public = {j: bytearray() for j in near}
    for _ in range(ROUNDS):
        local = {}
        for j in near:
            fds = counters[edge(i, j)]
            for k, (a, b) in enumerate(fds):
                choices = source.draw(N)
                contacts = observe(choices)
                local[j, k] = contacts
                word = counter_word(contacts)
                # Duplicate the sum so each endpoint can drain one counter.
                os.eventfd_write(a, word)
                os.eventfd_write(b, word)
        sync.wait()
        for j in near:
            for k, pair in enumerate(counters[edge(i, j)]):
                total = os.eventfd_read(pair[int(i > j)])
                public[j].extend(total.to_bytes(8, "big"))
                raw[j].extend(collect(local[j, k], total, i > j))
        sync.wait()
    for j in near:
        for a, b in counters[edge(i, j)]:
            os.close(a)
            os.close(b)
    # The observer is given every aggregate, including discarded decisions.
    ch.send_bytes(b"".join(public[j] for j in near))
    if receive(ch, 1) != b"Y":
        raise RuntimeError("acquisition rejected")
    links = {j: derive(pack(raw[j])) for j in near}
    # Each endpoint sends one masked row and its five directed tags.
    myrow = row(i, q, links)
    tags = b"".join(tag(links[j], i, j, 1, myrow) for j in near)
    first = submit(ch, myrow+tags)
    if first[i] != myrow+tags:
        raise ValueError("local row changed")
    for j in near:
        start = 160 + peers(j).index(i)*18
        expected = tag(links[j], j, i, 1, first[j][:160])
        if not compare_digest(first[j][start:start+18], expected):
            raise ValueError("first phase rejected")
    board = b"".join(packet[:160] for packet in first)
    # A peer that rejects phase one never issues these second-phase tags.
    second = submit(ch, b"".join(tag(links[j], i, j, 2, board) for j in near))
    for j in near:
        start = peers(j).index(i)*18
        if not compare_digest(second[j][start:start+18], tag(links[j], j, i, 2, board)):
            raise ValueError("second phase rejected")
    key = recover(i, q, board)
    # Diagnostic for the honest run. Deliberately excludes key and key digest.
    ch.send_bytes(lab_row(i, key, links))
    ch.close()


def inspect_totals(records):
    sizes = []
    for i, j in LINKS:
        block = WORDS*8
        start = block*peers(i).index(j)
        other = block*peers(j).index(i)
        data = records[i][start:start+block]
        if data != records[j][other:other+block]:
            raise ValueError("inconsistent counter copies")
        ones = 0
        for k in range(0, block, 8):
            w = int.from_bytes(data[k:k+8], "big")
            if w >> (2*N) != 2:
                raise ValueError("writer count")
            for pos in range(N):
                digit = (w >> (2*pos)) & 3
                if digit == 3:
                    raise ValueError("unexpected sum")
                ones += digit == 1
        sizes.append(ones)
    return sizes


def run(mode="local"):
    if not sys.platform.startswith("linux") or not hasattr(os, "eventfd"):
        raise RuntimeError("Linux with Python 3.10+ and eventfd required")
    ctx = mp.get_context("fork")
    sync, release = ctx.Barrier(6, timeout=TIMEOUT), ctx.Event()
    flags = os.EFD_CLOEXEC | os.EFD_NONBLOCK
    counters = {e: [(os.eventfd(0, flags), os.eventfd(0, flags)) for _ in range(WIDTH)]
                for e in LINKS}
    pipes = [ctx.Pipe(duplex=True) for i in NODES]
    children = [ctx.Process(target=endpoint, args=(i, counters, release, sync, pipes, mode))
                for i in NODES]
    parents = [p for p, _ in pipes]
    for child in children:
        child.start()
    for _, child in pipes:
        child.close()
    for bank in counters.values():
        for a, b in bank:
            os.close(a)
            os.close(b)
    release.set()
    try:
        records = [receive(p, 5*WORDS*8) for p in parents]
        sizes = inspect_totals(records)
        print("Input model =", {"local": "independent local OS draws.",
                                "biased": "local 1/4 and 3/4 probabilities with unequal-pair extraction.",
                                "crossed": "synthetic pulse pairs through the 58-cell crossed circuit."}[mode])
        print(f"Six endpoint processes. {len(LINKS)} links, {N*WORDS} trials per link.")
        print(f"All public sums matched. Split counts ranged from {min(sizes)} to {max(sizes)}.")
        enough = min(sizes) >= BITS
        for p in parents:
            p.send_bytes(b"Y" if enough else b"N")
        if not enough:
            raise RuntimeError("insufficient splits, no output")
        for size in (250, 90):
            board = b"".join(receive(p, size) for p in parents)
            for p in parents:
                p.send_bytes(board)
        differences = add(*(receive(p, 160) for p in parents))
        for child in children:
            child.join(TIMEOUT)
            if child.exitcode != 0:
                raise RuntimeError("endpoint failure")
        if differences != bytes(160):
            raise ArithmeticError("at least two outputs disagree")
        print("All 60 directed tags passed. All five masked 256-bit differences were zero.")
        print("The parent received no private contribution, retained split value, key or key digest.")
    finally:
        for p in parents:
            p.close()
        for child in children:
            if child.is_alive():
                child.terminate()
            child.join()


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--biased"], ["--crossed"]):
        raise SystemExit("usage: python3 live.py [--biased | --crossed]")
    run(sys.argv[1][2:] if len(sys.argv) > 1 else "local")
