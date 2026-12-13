"""Count explicitly instantiated SKY130 transistors in each schematic deck."""
from argparse import ArgumentParser
from pathlib import Path
from bench import FAMILY, make


def count(deck, blocks):
    sections = {"top": []}
    target = "top"
    for line in (blocks+"\n"+deck).lower().splitlines():
        words = line.split()
        if not words:
            continue
        if words[0] == ".subckt":
            target = words[1]
            assert target not in sections
            sections[target] = []
        elif words[0] == ".ends":
            target = "top"
        elif words[0].startswith("x"):
            stop = next((i for i, v in enumerate(words) if "=" in v), len(words))
            sections[target].append(words[stop-1])

    def devices(part):
        if part.startswith("sky130_fd_pr__"):
            return 1
        return sum(devices(p) for p in sections[part])

    assert sections["top"].count("rport") == 2
    assert (devices("inv"), devices("nand2"), devices("srlatch")) == (2, 4, 8)
    port, total = devices("rport"), devices("top")
    shunt = devices("opamp")+1
    assert total-2*port-shunt == 42
    return port, total-shunt, total


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("circuit", type=Path)
    parser.add_argument("pdk", type=Path)
    args = parser.parse_args()
    blocks = (args.circuit/"blocks.spice").read_text()
    print("arm,per_port,receiver,including_shunt")
    for arm in FAMILY:
        deck, _, _ = make(args.circuit.resolve(), args.pdk.resolve(), arm, 2002, False, .4)
        print(arm, *count(deck, blocks), sep=",")
