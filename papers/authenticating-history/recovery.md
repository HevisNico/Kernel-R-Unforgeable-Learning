# Can a single emission and a silence certify a change in the original receiver?

[Reproduction script](recovery.py) · [Expected output](recovery-results.txt) · [First contact](first.tex) · [Who benefits?](beneficiary.md) · [Equal access, page 7](read-once.pdf#page=7)

**Conditional result for Kernel R.** Four directions of the first contact select one physical receiver cell in a finite array. Every other receiver reaches the hard upper bound on its recovery rate $b$. The selected cell alone retains the ability to increase that rate. A live test detects the increase from one emitted pulse followed by silence during a known stimulus. The test never reads $b$, a gain, a reopening time or a stored copy of the four signs.

An accepted test proves that the **same cell** started the emission with $b<0.094$ and subsequently gained at least $0.30$ in $b$. No second emission in the array can pass, even with overlapping tests. The proof allows arbitrary admissible extra pulses after preparation, full disclosure of the state and cooperation between operators. Every subsequent recovery interval is more than 7.34 model time units shorter than the one the test identified. It assumes direct observation of the cell and actual delivery of the stimulus.

The distinction survives a change of operator. That is also the limit of the result. A second person can operate the original array with the first witness's help. The resulting evidence identifies a change in a cell. It cannot certify which person experienced the first contact.

## 1. What is observed?

Fix a finite collection of banks. Each contains eight source cells and sixteen receiver cells called rows. A row is wired for a word $w$ of four bits. Its bank and word describe its wiring at birth. They are public. No bank has a special initial state.

At time zero each of the four views $OA,AB,BC,CO$ supplies a pulse on one of two physical lines in the bank it touches. Write $(i_j,x_j)$ for the bank and line actually reached by view $j$. Allow a view to be absent. At most one line per view across the array can be active. This is a condition on the contact apparatus. In particular, a contact that hits two lines for the same view is outside the experiment.

**Theorem.** Under the preparation and observation conditions below, the following statements hold.

1. If all four views reach one bank $i$ with word $x$, a clean test after a quiet wait from the end of preparation succeeds on row $(i,x)$. The same test can be broadcast to every row.
2. Any successful test after preparation occurs on precisely this row. If a view is missing or the views reach different banks, no row can succeed.
3. Two successes must refer to the very same physical emission event. In particular, a fresh successful emission cannot follow or overlap the first test.

The last two statements allow arbitrary later inputs. Extra inputs can spend the opportunity before a legitimate test. Repeated reports of one event can be copied freely.

### Test interface

Each test has a public start time $T\ge162$. Times in this table are relative to $T$. A triple at $t$ means a canonical pulse on the central port C at $t$ and one on each outer port A and B at independent times in $[t,t+0.02]$.

| Time | Input in a clean test | Required observation on one row |
| --- | --- | --- |
| 0 | Triple | A measured FIRE in $(0,1)$ |
| 11.70 | Triple, required for every accepted test | No further measured FIRE through 12.71 |

Observe the row's actual output continuously, with timestamp error at most $0.01$ per event relative to the test clock. Require exactly one measured FIRE in $[0,12.71]$, in the indicated open window. Monitor from at least $-0.01$ through $12.72$ to cover the errors. FIRE is the start of an emitted pulse. The gap between any two FIREs exceeds 1.83, so these errors preserve event order.

Only the triple at 11.70 needs guaranteed delivery for exclusion and uniqueness. Require a complete execution through the observation window with at most one active raw pulse per port. All three challenge pulses must arrive in full, without truncation or replacement. A blocked delivery, an unobserved interval or a substituted output invalidates the test. The observer must follow the same physical output through a test. Rows may move between tests. Reporting a bank or word by name additionally requires the association with its original wiring. No theorem about an arbitrary device presented at an external socket is implied.

## 2. How the first four directions select a row

Use the [cell equations at the reference revision](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md). All cells start READY at exact rest with empty lines, gains $(0.3,1.2,0.3)$ in A,C,B order, $b=0.08$ and $50\le E\le100$. Use nominal thresholds and fixed, independently chosen per-port parameters within the relative $0.3\%$ box of [the cell bounds](same-disk.md). All pulses are canonical. Wires deliver full copies with the specified delays. The fan-out, sources, timing and uninterrupted preparation are protocol assumptions. No physical implementation of the wiring is claimed.

**Native sources.** At time zero every source gets A and B. Source $(i,j,s)$ gets C exactly when view $j$ hits line $s$ in bank $i$. Thus its auxiliary derivative at $0^+$ on C is $M_C\ln 4$ when hit and zero otherwise. The very same incident current drives the main charge towards FIRE. The auxiliary derivative records which line was active. There is no subsequent choice of a bit.

Before any later access, a source with only the outer pulses stays silent. A source hit on C emits once at an age in $(0.666,0.667)$. Wire its emitted pulse to both outer ports of every row in that bank with $w_j=s$. Take $j=0,1,2,3$ in cyclic order. Each connection has fixed delay in $16j+[0.334,0.353]$. The arriving pulses therefore fall in the first $0.02$ of the corresponding row slot. No controller reads or compares words.

| Start of slot | Input to every row | Additional input |
| --- | --- | --- |
| $1+16j$ for $0\le j<4$ | C at slot start | A and B from the matching source, if it fired |
| $65+16k$ for $0\le k<6$ | C at slot start | A and B everywhere at independent ages in $[0.50,0.52]$ |

There are no other inputs during preparation, which ends at 161. Row outputs do not feed back. During subsequent access the cells continue under the native pulse laws. The protocol provides no settings write, cell replacement or reset. Copying an observation, even an exact numerical state, has no term in those laws.

### Bounds used in the proof

Put $a=\ln4$, $D=\ln(5/2)$ and let

$$
h(u)=\frac{a}{a-1/2}\left(e^{-u/2}-e^{-au}\right),\qquad 0\le u\le1 .
$$

This is the READY charge above rest per unit gain for one pulse. It increases through age one. After the pulse its contribution decays with rate $1/2$. FIRE requires excess $0.9$. Write $L=0.3$, $C_0=1.2$, $G=C_0 e^{0.6}$ and $\epsilon=0.0005$.

For a rested sensor the MARK ends by age 0.042, ERROR starts after 1.095 and the cycle ends before 1.255. The work bound is below 242 even with one active pulse per port, so the pump preserves the energy interval. A full ERROR in READY adds 0.6 to the corresponding log-gain below cap. A full MARK during protection adds 0.1 to $b$ up to its cap of 1.1. FAST lasts one unit and SLOW ends when the integral of $b$ reaches $D$. Thus protection lasts between 1.83 and 12.5. The script rechecks the sensor, energy, cap and timing bounds using [the existing rational enclosures](read_bounds.py).

For the sources, $2Lh(1)<0.9$ and $1.8h(0.666)<0.9<1.8h(0.667)$. No gain changes during the raw pulses. Protection outlasts all currents on a firing source. This proves the claimed source behavior.

### Four slots implement a conjunction

Each slot begins with the row READY, sensors at rest and excess at most $\epsilon$. For a low central gain $C_0$ and both outer pulses the bounds are

$$
\epsilon+1.8h(0.60)<0.9,\qquad C_0h(0.72)+2Lh(0.70)>0.9 .
$$

The row fires after all MARKs and before any ERROR, so its gains and $b$ stay unchanged. With C alone, $\epsilon+C_0h(1)<0.9$. The cell remains silent and its central gain becomes $G$.

Once the centre has gain $G$, the row fires after 0.062 and before 0.46 with or without the outer pulses. Indeed $\epsilon+(G+2L)h(0.062)<0.9<Gh(0.46)$. Again all MARKs precede FIRE and all ERRORs occur under protection. The gain remains $G$.

All firing rows reopen before the next slot, after every raw pulse and sensor cycle has ended. A silent row has only C and its residual excess at the next slot is below $0.9e^{-15/2}<\epsilon$. These observations prove the slot assumptions by induction. After four slots the central gain is low exactly on a row that received all four matching source emissions. Every row still has $b=0.08$.

### Six identical slots convert the conjunction into a physical constraint

The high rows fire before 0.46. Both outer MARKs now occur under protection, increasing $b$ by 0.2 per slot until capped. In contrast a low row fires in $(0.90,0.96)$ by

$$
\epsilon+C_0h(0.90)+2Lh(0.40)<0.9,\qquad
C_0h(0.96)+2Lh(0.44)>0.9 .
$$

All its MARKs finish before FIRE. In both cases ERRORs begin after FIRE and end by $0.52+1.255<1.83$, so all gains stay fixed. All rows return to rest before the next slot. Six increments suffice even though five would leave $b=1.08$.

At time 161 the sole possible low row has $b=0.08$. Every other receiver has $b=1.1$ permanently. In particular, for any later $v\ge u\ge161$ and receiver $r$,

$$
0\le b_r(v)-b_r(u)\le
1.02\,\mathbf{1}\{\text{all four incident lines feed row }r\}.
$$

This bound follows from saturation and the sign of the native derivative. It concerns a change in the material receiver even when every operator knows exactly which row was selected.

## 3. Why the clean test works

Consider the unique selected row after a quiet wait. The triple at zero gives a FIRE at $F\in(0.60,0.72)$ by the first slot calculation. Its MARKs precede FIRE and its ERRORs are protected. The SLOW integral starts at $F+1$ with $b=0.08$.

Let $z=11.70$. Even if all three new MARKs raised $b$ immediately at $z$, the integral by $z+0.25$ could be at most

$$
0.08(z-0.60-1)+0.38(0.25)<D .
$$

Thus every new MARK is protected and $b=0.38$ by $z+0.062$. Conversely, if the row stayed closed through $z+0.40$, the integral would be at least

$$
0.08(z-0.72-1)+0.38(0.40-0.062)>D .
$$

The reopening is therefore between $z+0.25$ and $z+0.40$. The raw currents are still present. Each has age at least 0.23 on reopening. Even ignoring leakage, the entire remaining excess they can supply is at most

$$
1.8\left(e^{-0.23a}-1/4\right)<0.86<0.9 .
$$

The gains stay fixed until all raw currents have expired. There is no second FIRE. The test succeeds for every allowed timestamp error.

## 4. What silence proves under arbitrary later inputs

Fix any accepted test and let $F$ be its actual first emission time relative to the test clock. Thus $-0.01<F<1.01$. The continuous observation and timing allowance exclude any next FIRE through $z+0.99=12.69$.

**The row is still protected at $z+0.062$.** Otherwise it would be READY from that time until $z+0.99$, in the absence of another FIRE. All three challenge currents are active on this interval. At its start they are at most 0.062 old. The gains never decrease and the READY charge is at least its rest value. The excess at the end would therefore be at least

$$
1.8 e^{-0.062a}h(0.928)>0.91077>0.9 .
$$

Continuity would force a FIRE before the deadline. This argument also covers reopening exactly at the start of the interval. It uses no assumptions about the hidden sensor phases.

**Low initial recovery rate.** SLOW has lasted more than $11.762-1.01-1=9.752$ units. Monotonicity gives

$$
9.752\,b(F)< D,\qquad b(F)<0.094 .
$$

Only the original selected row can satisfy this necessary condition. It follows at once that missing or split contacts cannot yield a successful test.

**The increase is compulsory.** Consider each port when its challenge pulse arrives.

- If its sensor is READY, its charge is at least the rest value. The positive pulse starts a MARK no later than for a rested sensor. That MARK finishes before $z+0.062$.
- If the sensor is already in MARK, SILENT or ERROR, the current cycle started with a MARK less than 1.255 earlier. Even its earliest possible start is after $F$, and its MARK has finished or will finish by $z+0.062$.

In both cases a full MARK on this port lies inside the same protection interval. At a simultaneous transition either description supplies a full MARK. The three distinct ports together force

$$
b(z+0.062)\ \ge\ \min\{1.1,b(F)+0.30\}=b(F)+0.30\ \ge\ 0.38 .
$$

The energy gate stays open by the uniform work bound. Extra MARKs can only help this inequality. No later FIRE of the row can meet $b(F)<0.094$ because the next FIRE must come after this increase. All other rows are permanently at the cap. This proves uniqueness even for overlapping test clocks. Counting distinct physical events is essential here. Several monitors can describe the same emission.

**Observable consequence for the dynamics.** The accepted FIRE keeps the cell closed for more than 10.752 time units. Every subsequent FIRE, if any, reopens in at most $1+D/0.38<3.412$ units. The recovery interval has therefore shortened by more than 7.34 model time units. This bound needs no assumption about the later operator or the availability of another test.

### Independent check using two more emitted pulses

The conclusion can also be checked without using the argument about busy sensors. For this variant, extend continuous observation through 20.51 and require the **next two** measured FIREs in $(16,16.5)$ and $(20,20.5)$. In a clean run supply triples at 16 and 20.

After the challenge the row reopens before any ERROR. All gains therefore receive a full dose in READY. At 16 the residual excess is below $0.9e^{-(16-z-1.02)/2}$. Even with the raised gains this leaves the FIRE age above 0.062, and $Gh(0.46)>0.9$ puts it below 0.46. The row reopens before 20 because $0.46+1+D/0.38<4$. All raw inputs and sensor cycles have ended at reopening. The last triple gives the same FIRE bounds from rest.

For arbitrary extra pulses, the last two actual FIREs are less than 4.52 apart. FAST takes one unit. SLOW must therefore have accumulated $D$ in less than 3.52 units. At the third FIRE the rate exceeds $D/3.52>0.26$. Together with the initial upper bound this gives a second proof of a positive, unrepeatable change from the output times. A new qualifying first FIRE cannot be the second of this triple because its next gap would be shorter than 4.52 instead of longer than 14.98. From the third FIRE onward the recovery rate is already too high.

## 5. What is bound to the contact?

| Question | Result in this experiment |
| --- | --- |
| Is the word confidential before use? | No secrecy is required. The surviving row can reveal the whole word. |
| Does any accepted test consume a physical capability? | Yes. A change of at least 0.30 in the same row excludes any later qualifying emission. |
| Can a different row in the prepared population receive that change? | No. Every such row has already reached its cap. |
| Can a person who missed the contact benefit from the original row? | Yes, if the first witness gives that person control. The trajectory can be identical. |

The distinction is between the location of a physical change and the person who directs it. Give the same row, input schedule and observation channel to either operator. Nothing in the cell equations depends on the operator. Coupling identical physical histories gives identical decisions, even for an adaptive observer, as in the [attribution theorem](beneficiary.md). Neither the silence nor the increase in $b$ resolves that assignment. A personal guarantee would require a physically observable distinction that survives willing delegation. No such condition is assumed here.

Irreversible storage has a long history, including [Rivest and Shamir's write-once memory model](https://doi.org/10.1016/S0019-9958(82)90344-8). The calculation here concerns the recovery law of R, the actual input directions that leave one row below saturation, and what can be inferred from its emitted current. It makes no priority claim.

## Reproduction

Run from this directory with Python 3.10 or later, using only the standard library.

~~~sh
python3 -I -B recovery.py > actual-recovery.txt
diff -u recovery-results.txt actual-recovery.txt
~~~

The script checks the inequalities by outward-rounded rational enclosures. It also enumerates all $5^4=625$ input patterns for two banks, including absence and split incidence. The induction and the proof for arbitrary later inputs are analytic. The enumeration is a check on the wiring logic. This note does not claim a hardware trial or a machine-checked proof of the hybrid dynamics.
