"""Schedules for the paired tests. Gaps in us, solver step in ns, biases in V."""
from typing import NamedTuple


class Run(NamedTuple):
    arm: str
    seed: int
    trim: float
    trials: int = 32
    reverse: bool = False
    activity: bool = False
    bias: float = .3841
    step: int = 200
    gear: bool = False


CASES = {
    "reg": Run("learned", 2002, .39976),
    "reg_b": Run("learned", 2002, .39976, reverse=True),
    "off_a": Run("blocked", 2002, .39976),
    "clk_a": Run("clocked", 2002, .38925),
    "clk_b": Run("clocked", 2002, .38925, reverse=True),
    "rc_a": Run("rc", 2002, .40640),
    "rc_b": Run("rc", 2002, .40640, reverse=True),
    "new_k": Run("learned", 6901, .39217, 4),
    "new_c": Run("clocked", 6901, .41326, 4),
    "new_rc": Run("rc", 6901, .40849, 4),
    "load_k": Run("learned", 6901, .39217, 4, activity=True),
    "load_c": Run("clocked", 6901, .41326, 4, activity=True),
    "load_rc": Run("rc", 6901, .40849, 4, activity=True),
    "strong": Run("clocked", 2002, .38925, 4, bias=.380),
    "base_k": Run("learned", 0, .40004, 4),
    "base_c": Run("clocked", 0, .40004, 4),
    "base_rc": Run("rc", 0, .40004, 4),
    "fine_c": Run("clocked", 2002, .38925, 4, step=100, gear=True),
    "fine_rc": Run("rc", 2002, .40640, 4, step=100, gear=True),
    "feedback": Run("stepped", 2002, .40052),
    "feedback_b": Run("stepped", 2002, .40052, reverse=True),
    "step_h": Run("stepped", 6901, .40025, 4),
}

PAIRS = (("reg", "reg_b"), ("clk_a", "clk_b"), ("rc_a", "rc_b"),
         ("feedback", "feedback_b"),
         ("new_k", "load_k"), ("new_c", "load_c"), ("new_rc", "load_rc"))


def schedule(run):
    p = [(gap, 3-i if run.reverse else i) for gap in (7.2, 8.0, 8.8)
         for i in (1, 2, 2, 1, 2, 1, 1, 2)]
    return (p+[(8., i) for i in (0, 3, 3, 0, 3, 0, 0, 3)])[:run.trials]


if __name__ == "__main__":
    import shlex
    for name, run in CASES.items():
        cmd = [run.arm, "--seed", str(run.seed), "--trim", str(run.trim),
               "--trials", str(run.trials), "--bias", str(run.bias), "--step", str(run.step)]
        for flag in ("reverse", "activity", "gear"):
            if getattr(run, flag):
                cmd.append("--"+flag)
        print(name, shlex.join(cmd))
