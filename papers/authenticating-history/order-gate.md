# Can a learned order select the receiver that changes?

[Timing and wiring checks](order_gate.py) · [Expected output](order-gate-results.txt) · [Recovery proof](recovery.md) · [Attribution](beneficiary.md) · [Six-cell experiment, pp. 3–6](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ec0f97cb056ddf5246b1f475c226838ed6f45b6f/papers/hidden-actions/paper.pdf#page=3)

**Proposal for review.** In [PR 167](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/167), two training orders give the same nominal dates on ordinary replays. A command changes which output fires first. Both outputs fire. Here one permanently connected wire takes the **right** output to two ports of a receiver. The receiver turns a timing difference into a persistent change of gain. It needs no device to name the winner. The wire also carries the output of the last training lesson.

The construction replaces a row for every possible word with a single receiver and six learning cells per view, in addition to the two contact sources per view. This changes the experiment. The operator chooses **one** word after training. A wrong choice permanently closes the opportunity. The choice, its delivery and the common preparation that follows must be protected from interference.

## Claim and limits

Take $m\ge1$ views, indexed from zero, and finitely many banks. At first contact each view activates at most one sign line in one bank across the entire array. Views may be absent or reach different banks. A bank has $8m+1$ cells, including its sources. Fix the birth states, pulse law, links and schedule below.

After any quiet wait following training, supply a public word $y$ of length $m$ to all banks. At the end of preparation the receiver in bank $i$ has

$$
b_i=\begin{cases}
0.08 & \text{if each view }j\text{ reached bank }i\text{ on line }y_j,\\
1.1 & \text{otherwise.}
\end{cases}
$$

In the first case its gains are still the birth gains. There is at most one such receiver. The [live recovery test](recovery.md) then succeeds on that receiver under clean conditions. Under arbitrary subsequent admissible pulses, any successful test still requires that receiver and the matching word. At most one distinct physical emission can qualify. This last assertion concerns receiver outputs only.

For four views the new experiment uses 33 cells per bank, versus 24 for [the earlier array](recovery.md). At six views the corresponding counts are 49 and 76. The new count is linear in the number of views. The earlier array keeps a distinct physical output address for each word. Here the output identifies the bank for one already chosen word. These are different services.

## Wiring and schedule

Use the [reference pulse laws](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md), exact READY rest, empty lines, birth gains $(0.3,1.2,0.3)$ in A,C,B order, $b=0.08$ and energy 100. Use the fixed per-port parameter box of [the recovery experiment](recovery.md) for sources and receivers. Each six-cell block uses the nominal model of [PR 167](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ec0f97cb056ddf5246b1f475c226838ed6f45b6f/papers/hidden-actions/paper.tex#L76-L181). The argument also covers that paper's separate fixed initial log-gain offsets of at most 0.003 on the twelve used block ports. Exact equality of ordinary replay dates is only claimed for nominal blocks. Copies are canonical, with exact specified delays and simultaneous arrivals within each lesson mask. Public timing references are supplied by the protocol.

1. **At zero**, both sources for each view in each bank get A and B. Only a source on an incident line gets C as well. This gives exactly one emission on that source at $f\in(0.666,0.667)$ and none on an inactive source, by the [source bounds](recovery.md).
2. **Train one block per view and bank.** Line 0 is wired for AABEACCDB and line 1 for AACEABBDC. The letters have the local meanings $A=ac$, $B=ad$, $C=bc$, $D=bd$, $E=abcd$. Each of the two triples in the block gets the same lessons. Route copies of the source emission to every indicated input in lesson $k=0,\ldots,8$ with delay $0.334+32j+32k$. Thus lesson zero starts at $1+32j+\delta$ with $0<\delta<0.001$. When neither line fires the block receives no lessons.
3. **Keep the wire connected.** Each right output in a bank feeds both outer ports of its one receiver with delay 0.81. The left outputs have no connection to that receiver. For each view give the receiver one central pulse at $1+32j+256+2.76$. These pulses are unconditional.
4. **Choose the word.** Fix any $S\ge32m+258$. At $S+32j$ give each block for view $j$ the command $P=(abc,acd)$ for $y_j=0$ or $Q=(acd,abc)$ for $y_j=1$. The ordered pair lists the masks on the left and right triples. Give every receiver a central pulse two units later.
5. **Close preparation.** At $S+32m+16k$ for $k=0,\ldots,5$, every receiver gets C followed by A and B at independent ages in $[0.50,0.52]$. Preparation ends at $S+32m+96$. No other inputs are allowed through that time. The receiver outputs have no feedback. Start the recovery test at least one unit later under its original observation and delivery assumptions.

All training finishes before the first command. The receiver's consecutive central pulses are at least 30 units apart before the six closing slots. Those last slots are 16 units apart. No reset or disconnection occurs.

## From dates to gain

Use the [training table and crossing intervals of PR 167](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ec0f97cb056ddf5246b1f475c226838ed6f45b6f/papers/hidden-actions/paper.tex#L96-L181). In each trained block the right output is silent for eight lessons and fires on the ninth. Its date relative to that lesson is in $1+(0.648,0.659)+(0.306,0.310)$. For a command, the right output fires early exactly when the command bit equals the sign that selected the order. The table subtracts the appropriate central pulse date and includes the wire delay.

| Event | Right FIRE relative to block input | Arrival at A and B relative to C |
| --- | --- | --- |
| Lesson nine | $(1.954,1.969)$ | $(0.004,0.020)$ including $\delta$ |
| Matching command | $(1.724,1.737)$ | $(0.534,0.547)$ |
| Mismatching command | $(1.844,1.858)$ | $(0.654,0.668)$ |
| Missing view in this bank | None | None |

For the last row, the block is still at birth on the command. Even two active outer ports per upstream cell cannot fire it. The block supplies no output.

Write $L=0.3$, $C_0=1.2$, $U=Le^{0.6}$, $G=C_0e^{0.6}$ and $\epsilon=0.0005$. Use the unit response $h$ from [the recovery proof](recovery.md). Assume the receiver starts a slot READY with rested sensors and excess in $[0,\epsilon]$.

**Birth gains, early pair.** Both lesson nine and a matching command have outer delay at most 0.55. The bounds

$$
\epsilon+1.8h(0.60)<0.9,\qquad C_0h(1)+2Lh(0.45)>0.91567
$$

put FIRE strictly between 0.60 and 1. All MARKs finish before 0.592. All ERRORs occur under protection. The receiver learns nothing from this pair and its recovery rate stays fixed.

**Birth gains, late pair.** Through age one the excess is at most $\epsilon+C_0h(1)+2Lh(0.35)<0.9$. It can still increase after C expires. For $i=0,\ldots,66$, on the entire interval $[1+i/100,1+(i+1)/100]$ the upper bound is

$$
\epsilon+C_0h(1)e^{-i/200}
       +2Lh\left(\min\{1,(36+i)/100\}\right)<0.88673 .
$$

Indeed the central contribution decays, and the outer pulse ages never exceed $(36+i)/100$ there. The maximum response occurs at age one. Each port's ERROR starts after its own pulse expires, so changing a gain cannot amplify a remaining current on that port. By 1.67 all currents are gone. Silence gives the central gain $G$ and both outer gains $U$. With no pair, $\epsilon+C_0h(1)<0.9$ leaves only the centre raised.

**Raised centre.** In all remaining slots the outer gains are at most $U$. The bounds $\epsilon+(G+2U)h(0.20)<0.755$ and $Gh(0.46)>0.9$ force FIRE in $(0.20,0.46)$. Every ERROR ends by $0.67+1.255<0.20+1.83$, before reopening. The gains stay fixed. Some outer MARKs can increase $b$, which only helps saturation.

After a firing slot the receiver reopens at rest before the next slot. A silent slot before closure leaves residual below $0.9e^{-(30-1.67)/2}<\epsilon$. Thus the slot assumptions propagate. The centre is still low exactly when the bank received every view and matched every command. This is a conjunction implemented by one cell.

**Closing slots.** A high centre now fires before both delayed outer MARKs, adding 0.2 per slot up to the cap. A low centre still has both birth outer gains and fires in $(0.90,0.96)$ by the [six-slot bounds](recovery.md). It retains $b=0.08$. This proves the claimed state. The proof of the single emission and compulsory silence in [the recovery experiment](recovery.md) uses only these clean winning conditions, saturation elsewhere, native monotonicity and its live interface. It therefore applies from this later end of preparation.

## What this leaves open

The whole public schedule may be known. This construction establishes no secrecy for the word. Observing the successful run or the intermediate responses can disclose information. Nor does an operator have to be the original witness. Holding the signals fixed and changing who controls the same bank preserves every verdict under the [personal exclusion theorem](beneficiary.md). Testing a physical connection to the beneficiary remains a separate problem.

The [Lean work in PR 172](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/172) concerns the nominal six-cell theorem. The composition here is an analytic proposal with rational checks. It has no hardware validation or Lean proof.

## Reproduction

Run in this directory with Python 3.10 or later and the standard library.

~~~sh
python3 -I -B order_gate.py > actual-order-gate.txt
diff -u order-gate-results.txt actual-order-gate.txt
python3 -I -B recovery.py > actual-recovery.txt
diff -u recovery-results.txt actual-recovery.txt
~~~

The first script takes the block timing intervals as premises and checks the new connection bounds. It also checks the discrete training table and all $5^4\,2^4$ combinations of contacts and queries in two banks. For the upstream intervals run [check.py from the pinned six-cell study](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ec0f97cb056ddf5246b1f475c226838ed6f45b6f/papers/hidden-actions/check.py). The enumeration checks the logic of the four-view case. The induction covers any finite number of views.
