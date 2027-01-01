"""Stop gain updates during the first ERROR sections. See companion, Theorem 1."""

from math import exp, log, log1p

from native import network
from onset import A, CHOICES, G, LONG, SHORT, h, pairs, response, routes


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    critical = 0.9/h(1)
    needed = log(critical/G)
    rate = log(4)/0.15
    start = SHORT+1.10
    cut = start-log1p(-needed/0.8)/rate
    relay = response((LONG, LONG))[2]
    assert 0 < needed < 0.6
    assert relay < start < cut < start+0.15 < LONG+1.10
    assert abs(G*exp(0.8*(1-exp(-rate*(cut-start))))-critical) < 1e-12
    # In a lone pulse from rest the excess keeps rising up to expiry.
    assert A*exp(-A) > 0.5*h(1)
    # A weak port cannot use the residual from a pulse gone for 10 units.
    assert G*h(1) + 0.9*exp(-5) < 0.9
    print(f"Single-port threshold {critical:.10f}, log-gain increment {needed:.10f}")
    print(f"First relay {relay:.10f}, first ERROR {start:.2f}, freeze boundary {cut:.10f}")
    active = [b for b in CHOICES if len(set(b)) > 1]
    for b in active:
        typ = [ds.count(SHORT) for ds in pairs(b)]   # L=0, M=1, S=2
        early = {(typ[i], typ[j]) for i in range(3)
                 for j, _, d in routes(i, b[i]) if d == SHORT}
        assert early == {(0, 2), (1, 2), (2, 1)}
    print("All six active routings have early arcs L to S, M to S and S to M")
    print("Gain freeze relative to the common firing, runs to 90 from launch")
    print("Time           counts of new firings in the six active routings")
    for step in (-1e-3, -1e-5, 1e-5, 1e-3):
        t = cut+step
        rows = [network(b, freeze_at=t) for b in active]
        for dates in rows:
            assert abs(dates[0]-relay) < 1e-6
            if step < 0:
                assert 1 <= len(dates) <= 3 and dates[-1] < 38
            else:
                assert dates[-1] > 77
                assert all(y-x <= 12.400001 for x, y in zip(dates, dates[1:]))
        print(f"{t:.10f}  " + " ".join(str(len(row)) for row in rows))
    print("Expiry equality excluded. Later routing samples use native.py's default seed.")


if __name__ == "__main__":
    main()
