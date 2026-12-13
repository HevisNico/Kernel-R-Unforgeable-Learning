"""Paired physical controls for the two-port receiver. Synthetic trials only."""
from pathlib import Path
import argparse
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"supply-port"))
import island

island.prepare(HERE.parent/"staggered-contact")
paired = island.paired
FAMILY = ("learned", "blocked", "clocked", "rc", "stepped")
STROBE = 23.1       # us from the nominal first onset, common to both ports
FIXED = .3841       # 0.4 V minus half the nominal log-gain voltage


def swap(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Unexpected reference deck at {old}")
    return text.replace(old, new)


def conventional(text, arm, shift=0., bias=FIXED):
    """Reuse the mirrors, admission switches, FIRE circuit, supply and output loads."""
    start = text.index("ibs ibs 0 10u")
    end = text.index("vloads vdd portloads 0", start)
    port = text[start:end]
    front = port[port.index("xmin "):port.index("* sensor")]
    noise = port[port.index("vnzi "):port.index("* sequencing")]
    # Use the existing preset source as a shared, fixed mirror bias.
    if arm != "stepped":
        text = swap(text, "vinit vinit 0 {vinit}", f"vinit vinit 0 {bias}")
    logic = """vrefbias vmem vinit 0
xen rst en vdd 0 inv
xselect sen strobe sb vdd 0 nand2
xhold sb en q b vdd 0 srlatch
"""
    if arm == "rc":
        # PREB stays high after launch. RST rapidly clears the capacitor.
        # Two inverters restore the logic level before the common output buffer.
        logic = """vrefbias vmem vinit 0
rtime preb delay 5meg
ctime delay 0 12p
xclear delay rst 0 0 sky130_fd_pr__nfet_01v8 w=1 l=0.15
xedge delay db vdd 0 inv
xlevel db b vdd 0 inv
"""
    if arm == "stepped":
        # A stronger control. Reuse the integrator but replace the discharge
        # sensor and window comparator with a clocked decision on PB and EN.
        integrator = port[port.index("* integrator"):port.index("* window comparator")]
        offset = port[port.index("vnzo "):port.index("vnzi ")]
        logic = logic.replace("vrefbias vmem vinit 0\n", "")
        logic += "ibo ibo 0 10u\n"+integrator+offset+"""xstepb en pb strobe sib vdd 0 nand3
xstepi sib si vdd 0 inv
rstep vdd charge 35meg
xwrite charge si sum 0 sky130_fd_pr__nfet_01v8 w=0.42 l=0.15
"""
    text = swap(text, port, front+noise+logic)
    load = next(s for s in text.splitlines() if s.startswith("bloads "))
    # The three original timing drives are still present and charged to VDD.
    if arm == "stepped":
        text = swap(text, load, load.replace(" + max(0,i(vmbvrs))", ""))
        assert "vmbvrs" not in text
        assert "i(vmvrsti)" in text and "i(vmbvcmn)" in text and "i(vmbdrv)" in text
    else:
        text = swap(text, load, load.split(" + max(0,i(vmbvcmn))")[0])
        assert text.count("vmbvcmn") == 0
    assert "i(vmbpreb)" in text and "i(vmbrst)" in text and "i(vmbsen)" in text
    if arm == "rc":
        return text
    # Charge the common strobe driver in the same way as other local controls.
    tick = paired.T0*1e6+STROBE+shift
    extra = f""".global strobe
vtick tick 0 pulse(0 1.8 {tick:.12g}u 1n 1n 999n 440u)
rtick tick strobe 10k
ctick strobe 0 20f
"""
    text = swap(text, "vmaux vdd otherloads 0", extra+"vmaux vdd otherloads 0")
    return swap(text, "bmaux otherloads 0 i = ", "bmaux otherloads 0 i = max(0,-i(vtick)) + ")


def make(circuit, pdk, arm, seed, reverse, trim, bus=3.3, gear=False,
         shift=0., bias=FIXED, noisy=False, activity=False):
    text, _, plan = island.deck_for(circuit, pdk, seed, reverse, noisy, trim, 10., .02, bus)
    if arm == "blocked":
        # Disconnect the write path at both ports from power-up. SI is still
        # computed and observed. This is a circuit intervention, not a clamp.
        text = swap(text, "xmsi x si sum", "xmsi x 0 sum")
        text = swap(text, "xmsd x sd vcm", "xmsd x vdd vcm")
    elif arm in ("clocked", "rc", "stepped"):
        text = conventional(text, arm, shift, bias)
    elif arm != "learned":
        raise ValueError(arm)
    if gear:
        text = swap(text, ".temp 27", ".temp 27\n.option method=gear maxord=2")
    if activity:
        # A specified current load, not a model of a complete fingerprint unit.
        # 144 * 10 fF * 1.8 V = 2.592 pC per 400 ns, including both ramps.
        t = paired.FIRST*paired.PERIOD + paired.T0
        line = f"iact vdd 0 pulse(0 129.6u {t:.12g} 1n 1n 19n 400n)"
        assert text.endswith("\n.end")
        text = text[:-5]+"\n"+line+"\n.end"
    names = ["p", "vmem1", "vmem2", "x1.sen", "x2.sen", "late1", "late2",
             "local", "tank", "vdd#branch", "vbus#branch", "vret#branch", "vsink#branch"]
    if arm in ("clocked", "stepped"):
        names.append("strobe")
    if arm == "rc":
        names.extend(["x1.delay", "x2.delay"])
    if arm in ("learned", "blocked", "stepped"):
        names.extend(["x1.si", "x2.si"])
    save = ".save "+" ".join("i("+k.split("#")[0]+")" if "#" in k else "v("+k+")"
                             for k in names)
    lines = [s for s in text.splitlines() if not s.startswith(".save ")]
    assert lines[-1] == ".end"
    lines.insert(-1, save)
    return "\n".join(lines), names, plan


def run(a):
    deck, names, plan = make(a.circuit.resolve(), a.pdk.resolve(), a.arm, a.seed, a.reverse,
                             a.trim, a.bus, a.gear, a.shift, a.bias, a.noise, a.activity)
    if a.dump:
        a.dump.write_text(deck)
        return
    plan = plan[:a.trials]
    stop = 250e-6 if a.cal else (paired.FIRST+len(plan))*paired.PERIOD
    data, log = island.transient(deck, stop, a.step*1e-9, names, a.seed)
    for k, v in data.items():
        if not np.all(np.isfinite(v)):
            raise ValueError(k)
    print("Solver", *[s for s in log if "ngspice-" in s or "warning" in s.lower()][:6])
    t = data["time"]
    v = data["local"]
    print(a.arm, a.seed, "points", len(t), "rail V", v.min(), v.max())
    if a.cal:
        mask = t >= 210e-6
        avg = np.trapezoid(v[mask], t[mask])/np.ptp(t[mask])
        revised = round((a.trim+(1.8-avg)/4.5)*100000)/100000
        print("Idle", avg, "suggested trim", f"{revised:.5f}")
        return
    print("Gain biases at first test (V)",
          *[float(np.interp(paired.FIRST*paired.PERIOD, t, data[f"vmem{p}"])) for p in (1, 2)])
    np.savez_compressed(a.output, **data, arm=a.arm, seed=a.seed, plan=np.array(plan),
                        reverse=a.reverse, trim=a.trim, bus=a.bus, shift=a.shift,
                        bias=a.bias, gear=a.gear, step=a.step, noise=a.noise, activity=a.activity)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for name in ("circuit", "pdk"):
        parser.add_argument(name, type=Path)
    parser.add_argument("arm", choices=FAMILY)
    parser.add_argument("--seed", type=int, default=2002)
    parser.add_argument("--trim", type=float, default=.4)
    parser.add_argument("--step", type=int, default=200)
    parser.add_argument("--trials", type=int, choices=range(1, 33), default=32)
    parser.add_argument("--bus", type=float, default=3.3)
    parser.add_argument("--bias", type=float, default=FIXED)
    parser.add_argument("--shift", type=float, default=0.)
    for flag in ("reverse", "gear", "noise", "cal", "activity"):
        parser.add_argument("--"+flag, action="store_true")
    parser.add_argument("--dump", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__ or not (args.output or args.dump or args.cal):
        parser.error("Use assertions and provide --output, --dump or --cal")
    run(args)
