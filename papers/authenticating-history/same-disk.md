# Can the same disk return after an unobserved interval?

[Reproduction script](same_disk.py) · [Expected output](same-disk-results.txt) · [Related result on copied reports, p. 7](read-once.pdf#page=7)

**Conditional result.** A station touches one of two disks and receives a nonempty binary word $X$ through the first pulses on its outer ports. It can later act once on that same disk when the proposed word $Y$ equals $X$. The disks may coordinate their movements and share every record. The station need not track either disk between visits.

The extra physical fact is that two hard disks cannot pass each other in this channel. Kernel R stores which side was clear at first contact and which port received the pulse. The channel preserves the order of the disks. Neither the word nor the beam readings need to be secret.

![Two configurations related by translation. The left disk visits first, then the right disk. Only the beam on the visitor's side gets through.](same-disk.svg)

*One of eight beam pairs, with normal $(4,3)/5$. The labels describe positions. Both disks can reach the same station.*

## What counts as a success?

The output is a physical action at the point of contact. The station applies it only when a disk touches that point at the scheduled instant and all bit tests pass together. An empty station has no recipient. A record of a vote cannot trigger the action.

Under the conditions below the following statements hold.

1. **First use.** After a clean enrolment and an arbitrarily long quiet wait, the original disk with the correct word succeeds on its first regular test. The specified beam faults are allowed.
2. **Exclusion.** Every effective action is on the original disk and requires $Y=X$, even with extra admissible pulses after enrolment.
3. **Consumption.** There is at most one effective action. Extra pulses, empty visits or a partially successful test can cost the legitimate visitor its opportunity. Availability under interference is outside the claim.

The first FIRE times below are per reliable pair in a clean first test, measured in model time units from the first test pulse. A FIRE is the start of a cell's emitted pulse.

| Disk touching the station | Proposed bit | Actual first FIRE | Vote |
| --- | --- | --- | --- |
| Other disk | Either | Before 0.46 | No |
| Original disk | Incorrect | Between 0.70 and 0.85 | No |
| Original disk | Correct | Between 1.32 and 1.35 | Yes |

With additional pulses the clean timing intervals need not persist. The proof uses upper bounds for rejection and a compulsory gain increase for any reliable yes vote.

## 1. What the beams measure

Exactly two opaque unit disks move continuously without overlap in the closed rectangle $[-4,4]\times[0,2.5]$. Neither can leave or be replaced. Their centres belong to $[-3,3]\times[1,1.5]$. Consequently

$$
|x_1-x_2|\ \ge\ \sqrt{4-0.5^2}\ >\ 1.93.
$$

The sign of the horizontal difference cannot change. A disk touching the station at $(0,0)$ has centre $(0,1)$. Both ranks can visit. For example, with both heights equal to 1, translate the two horizontal coordinates from $(0,2.4)$ to $(-2.4,0)$.

For each of the eight unit normals

$$
(4,\pm3)/5,\quad(3,\pm4)/5,\quad(15,\pm8)/17,\quad(24,\pm7)/25
$$

send light across the full channel along two lines with that normal, one through $(-2.4,1.25)$ and one through $(2.4,1.25)$. Assume straight propagation and binary blockage. During each scan, including propagation, each centre stays within $1/8$ of its position at the associated contact or action. For example, a speed bound of $1/32$ over at most 2.75 time units suffices. Between visits only continuity and confinement matter.

At contact the other disk has $1.93<|x|\le3$. Its centre lies within $\sqrt{0.6^2+0.25^2}=0.65$ of the reference point on its side. That beam is blocked since $0.65+1/8<1$. The visitor's distance to either line is at least $0.6(2.4)-0.8(0.25)-1/8>1$ throughout the scan. The other disk is farther from the opposite line by the same estimate with $2.4+1.93$ in place of $2.4$. Thus the sole clear beam identifies the visitor's left or right rank. It supplies no additional random bit.

The order constraint is standard single-file geometry. See [Godfrey and Moore, p. 1](https://arxiv.org/pdf/1312.6037#page=1) and [Brader, Di Bernardo and Tschopp, p. 1](https://arxiv.org/pdf/2601.16642#page=1).

## 2. How the first pulse selects a cell

Each bit has eight separate pairs of fresh cells, one pair per normal. Within a pair a beam feeds its own cell. A clear path delivers the specified canonical pulse and a blocked path delivers none. The word $X$ records the actual initial port choices, with A for zero and B for one. The same choice reaches all reliable directions for that bit. The station does not receive a disk identifier.

Use the [cell equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) and the [initial conditions on page 2 of the read-once note](read-once.pdf#page=2). Start at exact nominal rest with nominal thresholds. Each sensor gain, drain rate and gain cap may vary independently by up to 0.3% and stays fixed throughout the experiment. Write

$$
a=\ln4,\qquad h(t)=\frac{a}{a-1/2}(e^{-t/2}-e^{-at}),\qquad 0\le t\le1.
$$

While the cell is READY, a whole pulse at constant gain $g$ contributes $g h(t)$ to the excess above rest, then its contribution decays at rate $1/2$ after expiry. A lower bound on gain gives the same lower bound on the contribution by positivity of the current. The firing threshold for the excess is 0.9. The initial outer and central gains are $L=0.3$ and $C=1.2$. A full ERROR while the main unit is READY multiplies the corresponding gain by $e^{0.6}$ up to its cap. Write $U=Le^{0.6}$ and $G=Ce^{0.6}$. Both lie below every allowed cap. Gains never decrease.

At rest MARK ends before age 0.042, ERROR starts after 1.095 and the cycle ends before 1.255. The interval from FIRE to reopening lies between $1+\ln(2.5)/1.1$ and $1+\ln(2.5)/0.08$, hence between 1.83 and 12.5. Work stays below 242, so an energy reserve initially at 100 stays positive. The script checks these inequalities using rational enclosures.

| Enrolment time | Cell on the clear side | Cell on the blocked side |
| --- | --- | --- |
| 0 | One pulse on port $x$ | No pulse |
| 1.26 to 1.38 | A and C, one pulse each | A and C, one pulse each |

The two common arrivals may have different dates in this interval. There are no other enrolment inputs. The first pulse is silent and raises the gain on $x$ to $U$ before 1.26. The blocked cell remains silent since $(L+C)h(1)<0.9$. Its central gain rises to $G$.

On the exposed cell the excess before 1.43 is at most $Lh(1)+(U+C)h(0.17)<0.9$. If the cell had not fired by 2.25, the excess would be at least

$$
Lh(1)e^{-0.625}+(L+C)h(0.87)>0.9.
$$

The two new pulses have ages in $[0.87,0.99]$ at that time. The residual from the first pulse supplies the missing charge even when $x$ was B. The FIRE therefore follows both MARK intervals and precedes both ERROR intervals. Protection covers their ends. The exposed cell keeps $U$ on $x$, $L$ on the opposite port and $C$ at the centre.

## 3. Reading one pair

Wait at least 20 units from the first pulse. Separate test starts by at least 16 units. The verifier uses one proposed bit $y$ for all directions of that bit. At a visit the clear beam selects a cell again. Fixed routing sends the following three whole pulses to it.

| Local time | Port |
| --- | --- |
| 0 | C |
| $d\in[0,0.05]$ | The outer port opposite to $y$ |
| $\tau\in[1.26,1.27]$ | C again |

On a reliable direction, the station delivers these pulses in full and observes both cells' actual FIREs directly. It can accept extra native inputs compatible with those deliveries. The model requires intact wiring and sensors. It excludes suppressing required pulses, fabricating FIRE records or changing the physical laws.

**Vote.** Take the earliest recorded FIRE of either cell with measured time at least $-13.1$. Vote yes only if that time lies strictly between 1.30 and 1.39. Timestamps have absolute error at most 0.01 and the detector supplies the needed record before the local action at 1.5. Silence gives no vote.

A yes vote implies that neither cell actually fired from $-13$ through 1.26. Any preceding protection ended before $-0.5$. The main charge remains at least its rest value while READY. Until the first FIRE, extra inputs contribute nonnegative current and can only increase the gain lower bounds.

**Other disk.** The selected cell was blocked at enrolment. Its central gain is at least $G$. Even the first C pulse alone forces a FIRE before 0.46 since $Gh(0.46)>0.9$. A prior FIRE in the guard also precludes a yes vote.

**Original disk, wrong bit.** The opposite of $y$ is the strong port $x$. Without a FIRE by 0.85 the excess would be at least $Ch(0.85)+Uh(0.80)>0.9$. On a clean first test the excess through 0.70 is at most $0.0005+(C+U)h(0.70)<0.9$. These bounds yield the early interval in the table.

**Original disk, correct bit.** In a clean first test the idle residue is below 0.0005. The first two inputs stay below threshold because $0.0005+(C+L)h(1)<0.9$. Both pulses expire before any corresponding ERROR. The first C gains a full dose before the second C arrives. Just before that arrival, the excess is

$$
s=(C+Le^{d/2})h(1)e^{(1-\tau)/2}+\rho,\qquad 0\le \rho<0.0005.
$$

At age $u$ of the second C the excess is $se^{-u/2}+Gh(u)$ until FIRE. The script bounds this expression below threshold at local time 1.32 and above it at 1.35 if firing has not yet occurred. Indeed the largest age at 1.32 is 0.06 and the smallest at 1.35 is 0.08. Up to age 0.09 the incoming current exceeds 0.45, the maximum leak below threshold. The crossing is unique, its recorded time is inside the voting window, and the unselected cell is silent.

### Why a reliable pair can vote yes only once

Consider a pair reliable at enrolment and at the visits in question. **A yes vote forces the selected central gain to reach at least $G$.** This holds even with extra native inputs.

- If the central sensor is READY at zero, its charge is at least the auxiliary rest value. The first C forces MARK by 0.021 and completes ERROR before 1.255.
- If the sensor is already cycling, the current cycle also finishes before 1.255. Its ERROR lasts less than 0.151. If ERROR was already underway at zero, it began after $-0.151$.

In both cases the entire ERROR occurs while the main unit is READY by the vote guard. The original visitor's cell therefore acquires at least $G$ centrally. The other cell has had that lower bound since enrolment. A later reliable test necessarily fires early or fails the guard. This proves consumption of the opportunity for a positive vote under this test. It makes no claim that every possible observation consumes the memory.

## 4. From pairs to a word

For each bit allow one arbitrary direction at enrolment and one at each consultation. Their indices can change. A faulty direction may produce an arbitrary vote. Throughout the experiment, including faulty and intermediate visits, all cells persist, gains cannot decrease and a faulty direction cannot disturb reliable directions. A failure of these assumptions is outside the fault model.

Require at least six yes votes out of eight for **each** bit at the same consultation. At least six directions are reliable both at enrolment and at a given visit. This gives first-use completeness in the absence of other interference. The other disk, or a single incorrect proposed bit, can obtain at most two yes votes on the affected bit.

Suppose two effective actions occurred. For any one bit, select six positive indices at each action. Their intersection contains at least four indices. Remove the faulty index at enrolment and one at each of those two visits. At least one pair remains reliable at all three times. Its two positive votes contradict consumption. The argument allows arbitrary intervening visits.

The construction uses 16 cells per bit, or 4,096 for 256 positions. **This is a storage count.** The eight views measure one rank redundantly. All the bits may be public. The result gives no entropy bound or human identity guarantee. The channel, optical coupling, faithful delivery, timing and contact actuator are additional physical assumptions. [Theorem 3 and the paragraph on trust](read-once.tex#L267-L285) still apply when two holders can supply the same inputs to the same object. Here the channel and beams constrain those inputs. Someone can still transfer control of a disk.

## Reproduce the checks

Run from the directory containing this note with Python 3.10+ and the standard library.

~~~sh
python3 -I -B same_disk.py > actual-same-disk.txt
diff -u same-disk-results.txt actual-same-disk.txt
~~~

[The script](same_disk.py) uses [read_bounds.py](read_bounds.py) and [guard_bounds.py](guard_bounds.py) for rational inequalities, then [first_cell.py](first_cell.py) for a separate floating-point check. The 1,024 logical cases combine the initial and current ranks, the actual and proposed bits and six monotone gain flags. The 571,536 quorum cases cover two six-element subsets and three choices of zero or one fault each. The 4,488 numerical cases vary the input delay, second C date, residue and gain pair.

These checks support the analytic proof. No physical apparatus, real key or Lean verification of this construction is involved. ChatGPT assisted with this note and its checks.
