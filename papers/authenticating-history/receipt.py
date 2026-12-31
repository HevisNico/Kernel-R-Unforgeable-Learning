"""Finite checks for receipt.md. Python 3.10+ standard library only."""
from itertools import product


def suitable(witnesses, owed, authorized, recipients):
    return owed <= authorized & recipients and (authorized | recipients) <= witnesses


def common_action():
    # Compare exhaustive policy search, intersection and a negative certificate.
    histories = range(3)
    actions = range(3)
    views = range(2)
    feasible = blocked = 0
    for table in range(1 << 9):
        ok = [{a for a in actions if (table >> (3*h+a)) & 1} for h in histories]
        for view in product(views, repeat=3):
            policies = any(all(policy[view[h]] in ok[h] for h in histories)
                           for policy in product(actions, repeat=2))
            common = all(any(all(a in ok[h] for h in histories if view[h] == v)
                             for a in actions) for v in views)
            certificate = any(
                all(view[bad[a]] == v and a not in ok[bad[a]] for a in actions)
                for v in views for bad in product(histories, repeat=3))
            assert policies == common == (not certificate)
            feasible += int(policies)
            blocked += int(certificate)
    print(f"{feasible+blocked} tables with views: {feasible} feasible, {blocked} blocked.")


def sharpness():
    witness, other = "witness", "other"
    for n in range(2, 17):
        # The operator and the only authorized person are always the witness.
        # At history h, only action h gives joint receipt.
        modes = set(range(n))
        ok = []
        for h in range(n):
            ok.append({a for a in modes
                       if suitable({witness}, {witness}, {witness},
                                   {witness, other} if h == a else {witness})})
        assert not set.intersection(*ok)
        for omitted in range(n):
            assert set.intersection(*(ok[h] for h in modes if h != omitted)) == {omitted}
    print("Sharpness for 2 through 16 actions: every history is necessary.")


def export():
    witness, other = "witness", "other"
    ok = {}
    for release, shared in product((False, True), repeat=2):
        authorized = {witness} if release else set()
        recipients = {witness, other} if release and shared else authorized
        ok[release, shared] = suitable({witness}, {witness}, authorized, recipients)
    assert ok[True, False] and not ok[True, True]
    # Give the verifier the actual word. A policy chooses release or refusal
    # independently for each of the 16 words. All are clean service cases.
    words = list(product((0, 1), repeat=4))
    alone = both = 0
    for policy in product((False, True), repeat=len(words)):
        alone += int(all(ok[a, False] for a in policy))
        both += int(all(ok[a, False] and ok[a, True] for a in policy))
    assert (alone, both) == (1, 0)
    print("65536 word policies: 1 works without sharing, 0 work with both cases.")
    # Positive control. Only the original two sites receive the local change.
    sites = {"object row", "reader row"}
    assert suitable(sites, sites, sites, sites)
    assert not suitable(sites, sites, sites, sites | {"a third site"})
    print("Local delivery passes for the original two sites and excludes a third.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    common_action()
    sharpness()
    export()
