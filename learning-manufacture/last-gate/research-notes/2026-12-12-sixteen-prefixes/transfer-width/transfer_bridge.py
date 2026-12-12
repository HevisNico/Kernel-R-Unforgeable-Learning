"""Use a verified gated witness or the weighted anchored construction."""
import anchored
import gated
import simultaneous


def build(inst, quick_only=False):
    """Return a table, fixed supports and the name of the successful method."""
    report = gated.solve(inst["f"], quick_only=quick_only)
    if report["status"] == "SAT":
        words = [report["assignment"]] * inst["k"]
        table, supports = anchored.realize(inst, words)
        if any(supports) or any(anchored.bad(inst["rows"], y) for y in table):
            raise ArithmeticError("invalid constant target")
        return table, supports, "verified constant"
    table, supports = simultaneous.improved_table(inst)
    return table, supports, "weighted fallback"
