# Can a first contact finish writing after the two faces separate?

[Timing study, PR 175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/175) · [First contact](shared-trace.md) · [Interval checks and simulation](silent_contact.py) · [Expected output](silent-contact-results.txt)

**Yes, in two ordinary R cells per view.** Each cell receives a triple and sends one echo across the actual contact. At time **13.50** the two sides can separate. Every pulse of this memory pair has expired. Both central gains still equal 1.2 and both recovery rates equal 0.18. With no more input, one central gain rises to $1.2e^{0.6}$ and the other stays at 1.2. Which one rises depends on the first sign. This works with independent link errors up to 0.020 and the fixed 0.3% parameter box below.

A later common test checks two things. The order of the responses gives the sign. A second pair of responses eight units later requires that **both** echoes arrived, even the one that never raised a gain. This second conclusion is for a specified omission experiment. It does not infer a partner's identity from timing alone.

![Each side sends one echo. The last echo ends before the gain write begins. After rest, two triple probes test reception and one central probe reports the sign.](silent-contact.svg)

## 1. From the first motion to a silent write

[PR 175, pause, pages 2–4](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8d96a152a247e79c0c844a27db6eecbfa3d57d89/papers/recursive-timing/pause.pdf#page=2) shows how a crossed echo can leave a gain difference after the last pulse expires. Its calibrated pair recovers a timing gap. The following variant uses the birth settings of this PR, one launch per cell, a full gain change and no recurrent train. It recovers the order of the two firings. It does not aim to reproduce the input gap.

### Preparation and wiring

Use the [reference laws](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) with outer gains 0.3, central gain 1.2, recovery rate $b=0.08$, energy 100, exact rest, nominal thresholds, empty links and fixed independent variations of up to 0.3% in the five per-port parameters. A triple is the same canonical pulse delivered to all three ports simultaneously. Its copies travel together. The central port is C.

Keep the [first four physical signs](shared-trace.md#1-what-is-given-to-the-verifier) of the same encounter. For each view use the [two sign sources](first-origin.md#2-a-rank-computed-by-r-during-the-first-episode) of the original acquisition. At time zero both receive the two outer pulses, and only the incident sign gets C. Its initial central sensor derivative is positive. Its source alone fires, at age $f$, where

$$
a=\log 4,\qquad h(t)=\frac{a}{a-1/2}(e^{-t/2}-e^{-at}),\qquad
1.8 h(f)=0.9,\qquad 0.666573<f<0.666574.
$$

Put a fresh memory cell on each side, called O and W for the object and witness positions. Wire **each** source to send a triple to each memory cell after the following delays. The firing source automatically selects the row. This is a fixed connection table. No controller stores the sign or selects another delay at read time.

| Active source | Delay to O | Delay to W | Cell writing later in silence |
| --- | --- | --- | --- |
| Positive | 1 | 1.56 | O |
| Negative | 1.56 | 1 | W |
| Synchronous control, separate experiment | 1.28 | 1.28 | Neither |

Both memory cells fire at age $f$ from their triples. Each firing supplies one echo to C of the other cell with delay 9.56 in either direction. The two launch delays and two echo delays have independent additive errors of magnitude at most $\eta$. Use $\eta=0.020$ unless stated otherwise. There are no other inputs. Keep the actual endpoints connected through time 13.50. Then disconnect the echo links before any read. No acquisition event for the memory pair remains on an external line. Other equipment in the [reciprocal experiment](paired-read.md) may still be preparing independently.

### Reopening calculation

For one receiver let $u$ be the time from its own firing to the arrival of its peer's echo. Write $v$ for the time from that arrival to the receiver's reopening. The launch MARK finishes before FIRE and its ERROR is protected. The echo arrives during SLOW. Its MARK increases $b$ by 0.10 from 0.08 to 0.18. Write $\mu$ for the mean age of that dose measured from echo arrival. Integrating the recovery rate from the end of FAST to reopening gives

$$
0.08(u+v-1)+0.10(v-\mu)=D,\qquad
v=\frac{D+0.08(1-u)+0.10\mu}{0.18},\qquad D=\log(5/2).
$$

The [parameter bounds](same_disk.py) give $0.019<\mu<0.042$. ERROR starts after age 1.095 and ends before 1.255. The unmodified closure lasts $1+D/0.08>12.45$, so even the latest echo MARK finishes under protection. The computed reopening ages confirm this use of the whole MARK. The conservative work bound in the script counts both the ERROR drain and actuation. It is below 245, keeping the energy gate open, and $1.2e^{0.6}<4(0.997)$ keeps the gain below its cap.

For the next table even $\eta\le0.025$ works. The relative age $u$ includes three independent errors, since the firing latency $f$ is common. For the early cell its centre is $9.56+0.56=10.12$. For the late one it is $9.56-0.56=9$.

| Receiver | Echo age $u$ from own FIRE | Reopening age $v$ from echo | Log-gain increment |
| --- | --- | --- | --- |
| Earlier FIRE | 10.045 to 10.195 | 1.014 to 1.094 | 0.6 |
| Later FIRE | 8.925 to 9.075 | 1.512 to 1.60 | 0 |
| Control, either | 9.485 to 9.635 | 1.263 to 1.343 | 0 |

All echoes expire before local admission reopens. In the first row the whole ERROR occurs in READY. Its gain increment is $8(0.10-0.025)=0.6$. In the other rows ERROR finishes under protection.

**A fixed separation time.** With $\eta=0.020$, every echo expires by $2f+11.12+2\eta+1<13.494$. The earliest exposed ERROR starts after $2f+11.12-2\eta+1.095>13.508$. Thus 13.50 lies strictly between the two events in every run. Only the early cell will write. The relative sensor phases and main charges or modes at separation can still differ. The two cells need not both still be closed. The opening of a local gate in [PR 175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8d96a152a247e79c0c844a27db6eecbfa3d57d89/papers/recursive-timing/holding.pdf#page=3) is a later event than the first sensor direction at $0^+$ here.

## 2. Two readings identify a missing echo

Use a common start $T\ge16$ and keep the echo routes disconnected. The only omissions considered here are loss of either or both whole echoes. Both launches are mandatory. Exclude substituted pulses, changes to gains and reconfiguration of the ports. An omitted echo leaves its receiver at $b=0.08$. Even this receiver reopens by $2f+1.56+0.025+1+D/0.08<16$. Every sensor has returned to rest. With no inputs the charges then stay at rest and the gains and rates stay fixed for any further wait.

Give both cells a triple at $T$ and another at $T+8$. Monitor the actual firings in the first time unit of each interrogation. Let $G=1.2e^{0.6}$. An unraised cell fires at age $f$ and a raised one at $f_H$ where

$$
(G+0.6)h(f_H)=0.9,\qquad 0.31<f_H<0.32.
$$

These bounds follow by substitution and monotonicity of $h$ up to age one. FIRE is after MARK and protects ERROR. A cell that received its echo has $b=0.18$ and reopens after $1+D/0.18<6.10$ from FIRE. The second triple gives the identical response. The same holds for any later triple spaced at least eight units apart until the terminal operation below.

**Necessity of the second reading.** Losing the echo addressed to the late cell leaves its first latency unchanged. But any receiver that missed its echo still has $b=0.08$ at the first read and fires at $f$. Even if the second triple added 0.30 to its recovery rate immediately on arrival, the accumulated SLOW integral at the second expiry would be at most

$$
0.08(9-f-1)+0.30 < D.
$$

It cannot admit any of that second pulse. Its second response is absent. Thus in this omission model both cells answer twice exactly when both echoes arrived. This checks an effect of the communication in each direction without querying an internal rate. Abort on a missing response.

In the complete case the first two readings give the following output. The same rule works with timestamp errors of 0.01 per FIRE using a gap threshold of 0.15. Correct signed pairs have gap above 0.346 and the control has gap zero. Use actual port correspondence to name the leader. Anonymous gaps alone do not distinguish the two signs.

| First and second triples | Recovered input | Central pulse at $T+16$ |
| --- | --- | --- |
| O early, W late | Positive | O alone fires |
| W early, O late | Negative | W alone fires |
| Synchronous twice | Control | Neither fires |

Run four copies in parallel, one for each original view. For a valid word require four consistent nonzero orders, two full pairs per view and the corresponding terminal responses. This tests each view's local exchange. It cannot establish that the same object supplied all four without the [physical connection conditions](first-origin.md).

## 3. A terminal response and what it removes

After the two complete triple readings send only C to each cell at $T+16$. Since $1.2h(1)<0.670$, the low central gain cannot fire the main unit. Its full exposed ERROR raises it to $G$. On the high side $Gh(t)$ reaches 0.9 between ages 0.45 and 0.46. This firing protects ERROR, leaving the gain at $G$. MARK was already over in both cases. Both central gains now agree. The two main charges may still differ.

Give a last common triple at $T+32$. The previously silent side has residual excess at most $0.9e^{-7.5}<0.0005$. Even this excess added to $(G+0.6)h(0.31)$ is below 0.9. By age 0.32 both cells have fired. Reopening sets their charges to rest. At $T+40$, each memory cell in every complete history has the same state relevant to future firing, for fixed fabrication parameters.

| Coordinate | Value |
| --- | --- |
| Main mode and charge | READY, 0.10 |
| Auxiliary modes and charges | READY, 0.025 on each port |
| Outer, central, outer gains | $0.3,G,0.3$ |
| Recovery rate | 0.18 |
| Currents and pending deliveries of the isolated pair | None |

**Scope of the equality.** The energy reserves need not agree. Their gates stay open under the indicated work bound, so they cannot affect subsequent firing for identical admissible inputs. The cleanup FIRE times themselves can differ. This is equality for future pulse observations starting at $T+40$, with no access to earlier logs, energy or other parts of the apparatus. It is weaker than equality of the complete state in [the balanced read](read-once.tex).

The two triple probes are deliberately repeatable. A controller allowed to omit the terminal operation could keep reading. Consequently the independent [live reciprocal test](paired-read.md#4-why-even-extra-pulses-cannot-separate-the-two-changes) still carries the one-use guarantee. No erasure of an exported classical value is claimed.

## 4. Two different delay tolerances

### One instant measured from the first trigger

Let $m_-$ solve $1.003h(m_-)=h(0.02)$. The earliest possible start of ERROR after echo arrival is

$$
e_-=m_-+1.08/1.003=1.09670872546\ldots
$$

because the largest sensor gain and both fastest MARK and SILENT rates can occur together. The latest expiry and earliest gain movement in the signed preparations are attained separately at

$$
2f+11.12+2\eta+1,\qquad 2f+11.12-2\eta+e_- .
$$

Indeed the two positive delays on the late-launch, early-receiver path independently reach either endpoint. Section 1 ensures full exposure for all $\eta\le0.025$. Thus a common instant **strictly** between the events exists exactly when

$$
\boxed{\eta<(e_--1)/4=0.02417718136\ldots}
$$

for this wiring. At equality the two extrema meet, leaving no positive timing margin. Every larger error box contains these limiting runs. This is a threshold for a common instant, not for whether a particular run still remembers its sign.

### Separation relative to the last observed expiry

Now allow the station to observe the last expiry and choose the nominal launch skew. Retain the echo delay 9.56. Seek a full write by the same mechanism, with the early cell reopening no earlier than the end of its raw echo and no later than its ERROR start. The next calculation is sharp for these two requirements.

Let $m$ and $\tau$ be MARK start and duration for that port, and $\sigma$ the SILENT duration. The MARK dose has mean age

$$
\mu=m+\rho\tau,\qquad
\rho=1/\log(5/4)-4\in(0,1).
$$

This follows by integrating the exponential MARK drain. Its ERROR begins at $e=m+\tau+\sigma$. The inequalities $1\le v\le e$ require

$$
1+\frac{D+0.10\mu-0.18e}{0.08}\le u\le
1+\frac{D+0.10\mu-0.18}{0.08}.
$$

The left endpoint is largest when $m,\tau,\sigma$ are all smallest, since each coefficient in $0.10\mu-0.18e$ is negative. The right endpoint is smallest at the same corner. Use $m=m_-$, $\tau=0.02/1.003$, $\sigma=1.06/1.003$. This leaves the uniform interval $[U_-,U_+]$ with endpoints approximately 10.022963 and 10.240557.

The actual $u$ spans an interval of width $6\eta$ around its chosen centre. Fit the centre at $(U_-+U_+)/2$ by setting the nominal launch skew $s_*$ to the exact midpoint minus 9.56, approximately 0.57176013. Use delays $1.28\pm s_*/2$. Then

$$
\boxed{\eta\le (U_+-U_-)/6=0.03626577204\ldots}
$$

is necessary and sufficient for these early-cell inequalities. Both active launch delays remain ordered. On the other side, and in the control, $u\le9.56+3\eta$. Even the smallest MARK mean gives $v>1.2541$ there, above the latest ERROR end, which is below 1.2538. These receivers stay unwritten. With both echoes present, the latest echo in a signed pair always goes to the early cell because the launch skew exceeds $4\eta$. Disconnecting 0.04 after the last expiry is safe since $e_- -1>0.04$. This rule observes expiry only and does not admit a common trigger-relative cut at the optimized limit.

## 5. What this changes for the first witness

Use the module alongside the original single-station acquisition. Require the four recovered signs to agree with the live row word and the independently read [continuing frames](whole-handoff.md). The echo cells do not replace the structural and delivery conditions of that result. Keep the memory cells isolated from additional inputs until the prescribed probes. In a combined mechanical experiment count all added cells in the closed population before release.

**Separation in the combined experiment.** Only the two memory cells have exhausted all their deliveries by 13.50. The [original preparation](paired-read.md#2-first-contact-and-preparation) needs copies delivered locally as late as 52.302, and its common schedule continues through 162. To separate the faces themselves at 13.50, put the first 0.10 of each original cross-device delay on the contact and the remaining delay on the receiving device. Then even the last full relay emission has crossed by $2f+0.334+0.10+1<2.77$. Keep those pending local copies intact. The memory echo paths are separate and last until their own expiry.

There are two distinct ways to schedule the reading.

* **Arbitrary silence.** Leave the memory subsystem empty of pending signals until the common test is requested. Its gain difference survives. If the witness can choose the start, the [outside instruction result](whole-handoff.md#4-can-someone-else-choose-the-actual-first-use) still applies.
* **A date fixed by the first trigger.** A separate rested R cell receiving a triple at zero emits at $f$. Give that pulse protected delay lines of lengths $170,178,186,202$ to supply the two triples, C and the cleanup triple respectively, so $T=f+170$. A copy at delay 190 launches the reciprocal test at $T+20$ on the homologous rows in parallel as in [the ranked read](first-origin.md#4-writing-and-consuming-the-relation). Check the unique successful row against the four memory outputs and the frames. Provide all required copies, simultaneous triple fan-out, direct monitoring and physical delivery guards. These dates are fixed by the trigger and wiring. The terminal C responses arrive before the live test. The reciprocal guard ends before cleanup. On failure, abort means withholding the service. Compulsory copies already in motion still arrive and can consume the rows. This removes the choice between two later request dates **conditional on the fixed launch, protected routes and continued availability of both faces**. The timer lines still contain pulses. There is no global silence in this version. At exact rest with no pending signals an autonomous R cell has no source of a new firing.

Neither schedule prevents a cooperating witness from handing over the assembled equipment, taking prior instructions or choosing whether to participate. The traces establish the timing relation and detect omissions within the stated controlled experiment. [PR 175, holding, page 7](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8d96a152a247e79c0c844a27db6eecbfa3d57d89/papers/recursive-timing/holding.pdf#page=7) also distinguishes a present difference from proof of the particular history that caused it. No human identity, secret key entropy or subjective persistence follows from the firing dates.

## 6. Reproduction

From this directory use Python 3.10+ and the local interval library. The first command needs only the standard library. The full run also uses NumPy and SciPy with the [existing nominal simulator](../../learning-manufacture/dichotomy/read-at-entry/cell.py).

~~~sh
python3 -I -B silent_contact.py
python3 -I -B silent_contact.py --cell > actual-silent-contact.txt
diff -u silent-contact-results.txt actual-silent-contact.txt
~~~

The analytic bounds use rational enclosures. The nominal simulator tests both signs, the synchronous control, all 16 corners of the four independent timing errors for each input at $\eta=0.020$, three waiting times and the nine echo-omission cases. The optimized tolerances are interval calculations, not a simulator sweep. Neither kind of check is a Lean proof or a physical experiment.
