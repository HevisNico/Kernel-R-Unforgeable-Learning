# The native cell under parameter perturbation: kill test of bridges M1, M2, M4 and of temporal competition

Simulation study in Python, on the native cell of kernel-R (`model/CELL.md`). Scripts and outputs are in this folder.

## Method

- **Simulator.** `pcell.py` is `read-at-entry/cell.py` with every CELL.md constant turned into a parameter, so each cell and port can be perturbed independently. The event logic is unchanged. At nominal it reproduces `cell.py` bit for bit (`check_nominal.py`: same FIRE dates, Δz and Δb differences exactly 0).
- **Parameter boxes.** Each of the 41 constants is perturbed independently:
  - global: a, κ, r, r_m, q_fire, q_fast, q_reopen, the actuation factors 8 and ½, b_max, b0;
  - per port: C, L_m, L_s, L_e, M, m_mark, m_silent, m_error, m_ready, initial gain.
  - Points per box: 1 nominal, 600 uniform samples and 200 random vertices (corners). T2 also uses exact corner extremes, via monotonicity.
- **Reachable gain grid** (per param point): z_i ∈ {ln g0_i + k·d_i}, clipped at ln C_i, with k = 0 up to the first capped level, and d_i = 8'(m_error,i − m_ready,i) the realised dose. At nominal: ports 0 and 2 have 6 levels (k = 0..5, 5 = cap); port 1 has 4 levels (k = 0..3; k = 2 sits at 3.98, only 0.4% under the cap 4).
- **Two engines.**
  - `ana.py` gives semi-analytic event times from closed forms: q − r = Σ g_i H(t − s_i), aux onset M_i h(u) = m_mark − r_m, then the exponential MARK/SILENT/ERROR phases. It powers the dense sweeps.
  - The event-exact simulator validates it. At ±0.3% the analytic FIRE dates match the simulator to ≤ 5e-12, and the fire/silent decision matches the G ≥ G* rule in every zero-skew run.

## T1 (M1, native batch lesson): PASS at ±0.3%, FAILS at ±10%

**Claim tested.** From rest, a pulse on S (|S| = 1, 2, 3) has two outcomes:
- FIRE with Δz = Δb = 0 everywhere;
- silence, with one whole ERROR dose (capped) on each port of S and nothing else.

**Coverage.** All 7 subsets × the full grid. Skews 0, 1e-3 and 1e-2: pairs in both orders; triples in all placements of (0,0,δ), (0,δ,δ) and (0,δ/2,δ). b ∈ {0.07, 0.1, b_max}.

**What the claim needs.** Four slacks must stay positive. A negative slack means a violation.

| slack (min over grid × subsets × skews × b) | meaning if negative | nominal, skew 0 | nominal, skew ≤ 1e-2 | ±0.3% box (801 pts) | ±10% box (801 pts) |
|---|---|---|---|---|---|
| F − (end of MARK of each pulse) | partial or whole b dose | 0.0171 | 0.0104 | **0.0092** (all ports capped, skew 0.01, vertex) | **−0.030**; 38% of points violate |
| (ERROR start) − F | partial z dose before the FIRE | 0.378 | 0.371 | 0.348 | **−0.093**; 3.2% of points violate |
| reopen − (ERROR end) | partial z dose after reopen | 11.26 (b = 0.08) | | 0.616 at b = b_max (≫ 1 in the band 0.07–0.1) | 0.068 at b = b_max |
| F − (last arrival) | a pulse arrives after the FIRE (whole b) | 0.057 | 0.050 | 0.0499 | 0.034 |
| aux cycle end − pulse end | re-admission of the raw pulse into the aux | 0.25 | | 0.243 | 0.043 |

**Event-exact confirmation** (`t1_sim.py`, `t1_sim.txt`). Full grid × subsets × skews, about 75k runs:

| points | violations | max dose error | G-rule mismatches | min E |
|---|---|---|---|---|
| nominal (b0 and b = 0.07), the 4 worst ±0.3% points, 8 random ±0.3% points | **0** | 1.7e-15 | 0 | 96.7 |
| the 4 worst ±10% points, 8 random ±10% points | 1,461 runs at 6 of 12 points | 0.54 dose | 0 | 96.3 |

The ±10% violations are of three kinds:
- **(a) Partial b dose (up to 0.18 dose).** The FIRE lands inside a pulse's MARK window. This needs high G (three ports near or at the cap) and happens even at skew 0.
- **(b) Partial z dose (0.27 to 0.70 dose) in a FIRE run.** A near-threshold FIRE comes after a port's ERROR has already started, because a fast aux corner shortens SILENT. The early z growth also advances the FIRE (F shifts by 0.016).
- **(c)** The same as (a), caused by a 0.01 skew.

**Other checks.**
- No cross-port write was seen in any run.
- No interference between simultaneous ERROR sections through q or E: in the silent branch the aux cycles are independent, and q never leaves READY.
- The energy gate never comes near closing (E ≥ 96.3).
- **Skew tolerance at nominal.** The FIRE branch breaks for skew ≥ **0.0258**: three capped ports, the last pulse's MARK straddles the FIRE.

**Verdict.** **No violation in the ±0.3% box**, so the M1 kill criterion is not met. The Lean lemma needs explicit hypotheses:
- skew ≤ 0.01. The certified slack there is only 0.009 time units, so the lemma needs a tight latency lower bound: min latency 0.0499 vs MARK end ≤ 0.041;
- b ≤ b_max is fine;
- the cap clipping as in `silent_step_exists`.

At ±10% the dichotomy is false as stated. It would need a restricted G range: no near-cap triple, and a margin from G* that keeps latency below the ERROR onset.

## T2 (M2, fire margin): uniform margin μ = 2.79% at ±0.3%; none from ±0.81%

- **Rule.** From rest the cell fires iff G_S = Σ_{i∈S} e^{z_i} ≥ G* = (q_fire − r)/h(1). At nominal G* = 1.61387. The rule matched the simulator in every zero-skew run.
- **Exact box extremes** (`t2.py`, `t2.txt`). Each capped term min(g0·e^{k·d}, C) is monotone in g0, the factor 8, m_error, m_ready and C. G* is monotone in q_fire, r, a and κ (checked). Corners therefore give exact worst cases.

**Nominal grid points closest to G\*:**

| S | doses k | G | (G − G*)/G* |
|---|---|---|---|
| {0,2} | (1,2) or (2,1) | 1.5427 | −4.41% |
| {0,1} or {1,2} | (0,0) | 1.5000 | −7.06% |
| {0,1} or {1,2} | (1,0) or (0,1) | 1.7466 | +8.23% (weakest firing state) |
| {0,1,2} | (0,0,0) | 1.8000 | +11.5% |

**By box:**

| box | G* range | uniform margin μ (worst grid point, worst corner) | grid points whose fire/silent outcome depends on θ |
|---|---|---|---|
| ±0.3% | [1.6046, 1.6232] | **2.79%**, at S = {0,2}, k = (1,2), silent side | 0 |
| ±0.81% | | 0 (critical half-width) | |
| ±1% | [1.583, 1.645] | none | 2 |
| ±3% | [1.523, 1.709] | none | 8 |
| ±10% | [1.326, 1.949] | none | 31; on 2000 random points, 90% flip at least one grid outcome |

**A second margin that M2/ScoreNet needs: cap contact.** Port 1 (g0 = 1.2) at k = 2 has g = 3.984, 0.40% below the cap 4. Whether k = 2 is already capped therefore depends on θ for every box half-width ≥ 0.076%, the ±0.3% box included. In part of the box the dose vector (z − z0)/d of port 1 is non-integer: 1.99 instead of 2. The fire predicate stays robust, because G barely moves.

**Verdict.** **A uniform margin exists at ±0.3% (μ = 2.79%)**, so this kill criterion is not met. It vanishes at ±0.81%. The ±10% box cannot carry any fixed design: G* alone varies by ±20%, and the dose grid spreads multiplicatively with k.

**For the Lean plan.** Certify μ and also a *cap margin*. One way: choose z0 for port 1 so that every grid level stays at least about 1% from ln C. Another: state ScoreNet with a certified per-port cap count K_i.

## T3 (temporal competition): four regimes robust at ±0.3%; certified-by-sampling blocked range (0.173, 8.158)

**Setup.** The reference setup of `dichotomy/native-competition/` (`t3.py`): lesson A is port 1 at the cap (g = C_1) at t = 1; lesson B is ports {0,2} at g0 = 0.3, arriving Δ later. Event-exact runs: a coarse Δ scan, then bisection of every edge to 1e-4.

| box | points | order merged→blocked→leak→free intact | merged/blocked partial-b window (lo, hi), width | blocked/leak partial-z window, width | leak/free partial-b window, width |
|---|---|---|---|---|---|
| nominal | 1 | yes | (0.1463, 0.1705), 0.024 | (8.348, 8.873), 0.525 | (12.582, 12.628), 0.046 |
| ±0.3% | 131 | **131/131** | lo ∈ [0.144, 0.149], hi ∈ [0.169, 0.173]; widths 0.024–0.025 | lo ∈ [8.158, 8.526], hi ∈ [8.698, 9.072]; widths 0.52–0.56 | lo ∈ [12.47, 12.70]; widths 0.044–0.049 |
| ±10% | 131 | 117/131 | widths 0.003–0.057; hi up to 0.261 | lo ∈ [2.21, 14.81]; widths 0.21–1.70 | widths 0.003–0.18 |

- Every dose outside the edge windows is whole.
- **At ±10%,** 14 of 131 points add a **"mixed" regime**: one B port leaks while the other is still blocked, because the per-port aux timing differs. Doses stay whole per port but are no longer uniform across the lesson.
- **Sampled-safe "blocked" Δ range:** **(0.173, 8.158)** at ±0.3% and only (0.261, 2.210) at ±10%.

**Edge positions vs gains and b** (nominal parameters):

| variation | merged/blocked window | blocked/leak window | leak/free window |
|---|---|---|---|
| A g = 4 (reference) | 0.146–0.171 | 8.348–8.873 | 12.58–12.63 |
| A g = 2.19 | 0.385–0.418 | 8.604–9.129 | 12.84–12.89 |
| A g = 1.815 (weakest firing single) | 0.561–0.606 | 8.806–9.331 | 13.04–13.09 |
| B = {0} only (one knock) | 0.151–0.173 | 9.873–10.211 | 12.60–12.63 |
| b0 = 0.07 | 0.146–0.171 | 9.548–10.127 | 14.22–14.26 |
| b0 = 0.10 | 0.146–0.171 | 6.667–7.117 | 10.30–10.34 |
| b0 = 0.2 | 0.146–0.171 | 3.306–3.606 | 5.73–5.76 |
| b0 = 0.3 | 0.146–0.171 | 2.186–2.436 | 4.20–4.23 |
| b0 = 0.6 | 0.146–0.171 | 1.090–1.265 | 2.68–2.70 |
| b0 = 1.1 (cap) | the regime sequence collapses to merged → partial(0.9–1.15) → free: blocking still writes no z but leaves **no b trace** | | |

What sets each edge:
- **Lower edge:** A's latency L_A, as L_A − (MARK end ≈ 0.04).
- **Upper edge:** the reopen date, as ln(q_fast/q_reopen)/b. b includes the doses written by the knocks themselves.

Across the A-gain grid and the b band [0.07, 0.1], a conservative schedule window is about **(0.65, 6.4)**.

**Verdict.** **The regimes are robust in the ±0.3% box**, so this kill criterion is not met. Edge widths and positions move by less than 0.4 time units, which leaves a wide certifiable blocked slot.

**Caveat for the plan.** Temporal competition writes b: one whole dose per knocking port. Each blocked lesson therefore shrinks the next present and the blocked window: its upper edge falls from 8.2 to 2.2 at b = 0.3 and to about 0.9 at the cap. At the cap the anonymous "count" trace disappears. A `native_block_step` lemma must carry b in its hypotheses, and a curriculum must either schedule Δ as a function of b or bound the number of blocked lessons (about 10 knocks to the cap). M5's "b is invariant" holds for M1, but **not** for competition lessons.

## T4 (M4, timing at depth): workable at depth 4 in the ±0.3% box with 2-input coincidence cells; fails at ±10%

**Follow-up.** The [clocked interface](framed-interface/README.md) derives the critical gap of the nominal locked pair at rest and uses reference pulses to restore the timing window at every depth. The [input-triggered version](framed-interface/BURSTS.md) uses the remaining pulse current at reopening to bound the skew tolerated by its collector. Both constructions have design-specific tolerances. The experiments below use the original perturbation model.

**Latency.** From rest, L(G) solves h(L) = (q_fire − r)/G. It is strictly decreasing:

| G | 1.62 | 1.75 | 2 | 3 | 4 | 6 | 8 | 12 |
|---|---|---|---|---|---|---|---|---|
| L | 0.972 | 0.718 | 0.530 | 0.282 | 0.195 | 0.121 | 0.088 | 0.057 |

**Layer 1 (the learning cells on the reachable grid).**
- Nominal: 122 distinct firing G in [1.747, 12], latency in [0.057, 0.722], so a spread of 0.665. The smallest gap between latencies is 1.7e-5, so the latencies form a finite certificate.
- ±0.3% box: spread **0.687**.
- ±10% box: spread 0.959.

**Coincidence cell.** A 2-input AND with fixed weight w per port. Its ports are non-learning (cap = initial gain).
- One input stays silent iff w < G*.
- Two inputs with skew δ peak at w·h(1)·ρ(δ), with ρ ≈ 1 + e^{−κδ}: ρ = 1.94 at δ = 0.25, 1.63 at 1, 1.37 at 2, 1.14 at 4.
- So a window separating "both fired" from "one fired" exists for any finite spread, with margin ≈ (ρ(S) − 1)/(ρ(S) + 1).

**Spread does not accumulate.** The output is anchored to the second input, and the latency after the second input shrinks as the first input's charge grows. Propagated worst-case spread, with every cell independently in the box (81 variants per layer, `t4b.py`):

| chain (w = G*_nom·(1 − μ)) | depth 1 | d2 | d3 | d4 | worst coincident margin | worst single-input margin |
|---|---|---|---|---|---|---|
| AND×3, μ = 0.27, ±0.3% | 0.687 | 0.694 | 0.702 | 0.709 | +25.9% | +26.6% |
| AND×3, μ = 0.2, ±0.3% | 0.687 | 0.693 | 0.699 | 0.705 | +38.0% | +19.5% |
| race → AND → OR(w = 4) → AND, ±0.3% | 0.687 | 0.693 | 0.802 | 0.808 | +34.9% | +19.5% |
| AND×3, μ = 0.2, ±10% | 0.959 | 1.165 | 1.439 | **fails** (−1.3%) | | +2.6% |
| AND×3, μ = 0.1, ±10% | 0.959 | 1.123 | 1.286 | 1.45 | +14.2% | **−9.5%** |

- **3-input AND** (any aligned pair must stay silent): margin 13.1% at spread 0.687 and 7.9% at 1.0. It fails for spread ≥ 1.52. Fan-in 3 coincidence is usable here, but 2-input is far safer.
- **Event-exact check of the 2-input cell** (nominal, μ = 0.2):
  - FIRE dates match the analytic ones to 1e-6 for skews 0 to 2;
  - skew 3 stays silent; a single input stays silent;
  - Δz = Δb = 0 throughout.
- **Design constraints found.**
  - (i) Coincidence and OR cells must be **non-learning**. With skew ≳ 0.95, the first input's ERROR starts before the FIRE, which would write a partial z dose on a learning port.
  - (ii) In the box, "cap = initial gain" leaves a one-time creep of at most 0.6% when C_i > g0_i. Margins absorb it.
  - (iii) OR cells hit by a second input during their present get a protected MARK, so their b grows. This is harmless for timing from rest, but it leaves the b band assumed by `firing_step_exists` (7/100 ≤ b ≤ 1/10). The lemma needs the general band b ≤ b_max.

**Verdict.** **Workable at depth 4 in the ±0.3% box** (spread ≤ 0.81, two-sided margins ≥ 19%), so the M4 kill criterion is not met. No latch or clock is needed. At ±10% no fixed-weight AND chain keeps both margins positive at depth 4; depth ≤ 3 works with only about 3–4% margins. A clocked third port could re-time each layer and stop the spread growing, if a wider box were ever needed.

## Overall verdict and implications for the Lean plan

| test | kill criterion | result |
|---|---|---|
| T1 / M1 | any violation in the ±0.3% box | **not killed**: 0 violations in about 75k exact runs plus 801 × 12k analytic cases. Killed at ±10%. |
| T2 / M2 | no uniform margin | **not killed**: μ = 2.79% at ±0.3%; gone beyond ±0.81% |
| T3 / competition | regimes not robust | **not killed** at ±0.3% (131/131 intact; blocked-safe Δ ∈ (0.173, 8.158)). At ±10%, partly mixed. |
| T4 / M4 | spread unworkable at depth 4 with no fix | **not killed** at ±0.3% (spread 0.69 → 0.71 at depth 4; margins ≥ 19%). Fails at ±10%. |

**Bridges that look provable, with the ±0.3% box only:**
- **M1** `native_batch_step`. Required hypotheses:
  - simultaneity, skew ≤ 0.01; the nominal break is at 0.026;
  - b ∈ [0.07, b_max];
  - a latency lower bound ≥ 0.0499 against MARK end ≤ 0.041 (this is the tight one: slack 0.009);
  - ERROR onset ≥ F + 0.35;
  - aux cycle end ≥ pulse end + 0.24.
- **M2** with μ = 2.79%. The plan's margin hypothesis in the sketch is satisfiable.
- **M4** as finite latency certificates, with 2-input non-learning coincidence cells.

**Needs a redesign or an extra hypothesis:**
- **Cap margin for port 1.** z0 = ln 1.2 puts k = 2 at 0.4% under the cap, so ScoreNet's per-port cap count is box-dependent. Change z0, or state the theorem with capped counts certified per port.
- **Temporal competition.** Blocking writes b, so the safe Δ window depends on history: upper edge 8.2 at b = 0.08, 2.2 at b = 0.3, about 0.9 at the cap. At the cap the trace vanishes. `native_block_step` needs b in its statement, plus a bound on the number of blocked lessons or a b-dependent schedule.
- **`firing_step_exists`.** Its b band 7/100–1/10 must be widened for downstream OR cells and any cell that is ever knocked.
- **Wider boxes.** Nothing carries over to ±10%: M1 fails, M2 has no margin and M4 fails at depth 4. The physical theorem should be stated for boxes up to about ±0.8%.

**Not tested here:** M3 (fan-in-3 Goldreich gadget equivalence), and multi-lesson histories beyond single steps.

## Files

| file | contents |
|---|---|
| `pcell.py` | parametrized simulator |
| `check_nominal.py` | bit-identity check against `cell.py` |
| `ana.py` | closed-form event times |
| `t1_ana.py` | T1 dense sweep → `t1_ana_0.003.txt`, `t1_ana_0.1.txt` (the 1.9 MB JSON files it also writes are not committed; `t1_sim.py` reads them, so run `t1_ana.py` first) |
| `t1_sim.py` | T1 event-exact validation → `t1_sim.{txt,json}` |
| `t2.py` | T2 margins → `t2.{txt,json}` |
| `t3.py` | T3 edges → `t3_nominal.*`, `t3_0.003.*`, `t3_0.1.*`, `t3_bdrift.txt` |
| `t4.py`, `t4b.py` | T4 latency and chains → `t4.txt`, `t4b.txt` |

Run every script from this folder (`python3 t1_ana.py`, …). They need `numpy` and `scipy`.
