# Can a live reading leave a joint trace in the object and the reader?

[Reproduction script](paired_read.py) · [Expected output](paired-read-results.txt) · [Single receiver](recovery.md) · [Reading interventions, PR 158](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/72dac7ac70ecb8697d5d4e446089d98c4fbafa9d/papers/one-frame-sampling/reading.tex#L868-L922) · [Personal attribution](beneficiary.md)

**Conditional result.** One object emits four first-contact signals. A reader receives them and sends pulses back. Later the object can be presented with any reader in the prepared population. If a live test succeeds, the original two receiver cells must both change during the **same interval**, even with additional admissible inputs after preparation.

For at least 0.009 model time units all six auxiliary sensors are in MARK together. Each cell's recovery rate $b$ increases by more than 0.120 in that common interval and by exactly 0.30 across its full return pulse. The verifier observes two emission times and the ensuing silence under a specified reciprocal pulse connection. It never reads a sensor mode or $b$.

The experiment distinguishes operating the reader from substituting its outgoing signal while bypassing it. It cannot distinguish two people who control the same physical pair under identical conditions.

## 1. What changes when the reader is bypassed?

The following comparisons concern separate preparations with the same four signs, initial conditions, component parameters and public schedule. In the first four rows the object receives exactly the same currents throughout preparation. “Pair” means that after a quiet wait the two original cells pass the test in Section 3.

| Intervention at first contact | Object retains an eligible cell | Reader retains an eligible cell | Pair |
| --- | --- | --- | --- |
| Live reader, all four views | Yes | Yes | Yes |
| Operate the reader and substitute an exact copy of its output towards the object | Yes | Yes | Yes |
| Bypass the reader and supply the same return to the object | Yes | No | No |
| Keep all pulses, delay only the final B input on the reader's receiving rows by 0.90 | Yes | No | No |
| Reproduce every input at the original physical ports with its original timing | Yes | Yes | Yes |
| Hand the live pair and all information to another operator after preparation | Yes | Yes | Yes |

The fourth row keeps each port's pulse count and integrated raw current fixed. It changes the timing of one branch. It does not assert equality of dissipated work. Together the controls show why observing only the object, counting pulses or substituting a display cannot settle what happened inside the reader.

## 2. First contact and preparation

Use the [reference cell laws](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) and the [single-receiver bounds](recovery.md). Every cell starts READY at exact rest with empty lines, gains $(0.3,1.2,0.3)$ in A,C,B order, $b=0.08$ and energy in $[50,100]$. Thresholds are nominal. The five per-port parameters are fixed independently in their relative $0.3\%$ boxes. There is one active raw pulse slot per port. All links below deliver complete canonical copies with the specified delays. The work bound below 242 keeps the energy gate open.

The object has eight source cells and sixteen receiving rows. Each of finitely many readers has eight relay cells and sixteen receiving rows. One row means one cell wired for a four-bit word. There is no stored identity or private word. The first-contact wiring is an assumption on actual connections, and the timed sources and fan-out are part of the protocol.

At time zero each of the four views $j=0,1,2,3$ either supplies no signal or connects one object sign line $s\in\{0,1\}$ to one reader. A split contact can reach different readers for different views. A single view cannot reach several readers. For a live contact:

1. All object sources get A and B at zero. Only the source for an incident sign gets C as well. The incident current gives that sensor the right derivative $M_C\ln4$ at zero and the main cell a third input. Only this source for that view fires, at $f\in(0.666,0.667)$.
2. The connected reader's corresponding relay gets simultaneous copies on all three ports at $f+0.334$. It emits at $Y=2f+0.334$. The two firing ages agree because the rested main dynamics and birth gains agree. The sensor variations do not change gains before FIRE.
3. For each of the two devices, route the source pulse to A and the relay pulse to B on all rows with $w_j=s$. Use respective delays $1.334+16j$ and $0.334+16j$. In particular the reader's output travels back to the object. Give **all** rows on all devices C at $2+16j$. Relative to C the two outer arrivals are in $(0,0.001)$ and $(0,0.002)$.
4. For the fourth view only, an additional copy of the relay pulse goes to C of these same rows with delay $0.334+48+2.30$ from the relay. Its age relative to the public C lies in $(2.30,2.302)$. This copy is independent of the B branch used in the timing control.
5. Give every row six common slots at $66+16k$, $k=0,\ldots,5$. In each slot C arrives at zero and A and B independently at ages in $[0.50,0.52]$. Preparation ends at 162. No extra inputs or test links are present during preparation. Every reader, including a bypassed reader, receives the entire public schedule.

A bypass leaves the object-facing A signal unchanged and supplies the same relay waveform to the object's B and fourth-view C branches. The bypassed reader receives none of that view's contact currents. The substituted signals specify the matched intervention of PR 158. No detector is given the choice of intervention.

### Which rows survive?

Write $L=0.3$, $C_0=1.2$, $U=Le^{0.6}$, $G=C_0e^{0.6}$, $a=\ln4$, $D=\ln(5/2)$ and $\epsilon=0.0005$. Let $h(u)=a(e^{-u/2}-e^{-au})/(a-1/2)$ for $0\le u\le1$. This READY pulse response increases to age one, then its contribution decays with rate $1/2$. FIRE requires excess 0.9 above rest. A full exposed ERROR adds 0.6 to log-gain. A full protected MARK adds 0.1 to $b$ up to the cap of 1.1.

At birth gains a complete pair produces FIRE between 0.60 and 0.72. All MARKs finish first and all ERRORs are protected. With at most one outer pulse the excess is at most $\epsilon+(C_0+L)h(1)<0.837$. Silence raises the central gain to $G$. Once raised, the centre forces FIRE in $(0.20,0.46)$ even with outer gains up to $U$, since

$$
\epsilon+(G+2U)h(0.20)<0.755,\qquad Gh(0.46)>0.9 .
$$

These bounds apply slot by slot. A silent ordinary slot leaves residual below $0.9e^{-(15-0.002)/2}<\epsilon$. Firing rows reopen at rest. The earliest reopening is more than 1.83 after FIRE, the latest less than 12.5. A rested sensor finishes MARK by 0.042, starts ERROR after 1.095 and finishes its cycle before 1.255.

On the row matching all four views the additional C of the fourth view arrives under protection. It writes one full MARK on each side. Both selected cells now have $b=0.18$ and their birth gains. A row that previously missed a view may also receive this MARK. Its high central gain persists. Even in the timing control at most two protected MARKs occur in this slot, so a row firing on the first group stays closed past the last ERROR, by $0.20+1+D/0.28>2.302+1.255$.

During the six common slots a high row fires before both outer MARKs. Six increments of 0.2 suffice to cap it from any initial rate at least 0.08. A low row fires in $(0.90,0.96)$ by the [six-slot calculation](recovery.md), so its MARKs precede FIRE. Thus the object has a single uncapped row for a complete word. Under the live schedule and the controls above, a reader has one exactly when it received all four matching pairs at the prescribed times. Missing views leave no pair. A split can leave the object alone eligible.

### Why the equal-dose control loses the reader

Delay the final B on the reader's matching branches by 0.90, leaving the C copy and the object return unchanged. For a still-low row with A early and B at age in $(0.90,0.902)$, through age 1.02 the excess is bounded by

$$
\epsilon+(C_0+L)h(1)+Lh(0.12)<0.882 .
$$

Then only B can still be active. At threshold the derivative would be at most $La-0.45<0$, excluding an upward crossing. Each ERROR starts after its own current expires. The centre therefore receives a full dose before the additional C. All earlier sensor cycles have finished by $0.92+1.255<2.30$.

That additional C now fires the high row. The excess through its first 0.042 units is below $0.9e^{-0.19}+Gh(0.042)<0.9$ using the quiet gap after the delayed B expires. FIRE follows before 0.46 and reopening before $2.302+0.46+12.5<16$. The high centre persists. This proves the fourth control, including the return to the common schedule.

## 3. A reciprocal test with no readout of internal state

After preparation the physical rows may move and the operators may cooperate. Allow arbitrary further admissible pulses, exact knowledge of the state and arbitrary computation. The population is closed. There is no settings write, cell replacement or reset. Require complete executions with no lost or blocked mandatory deliveries.

Choose an object row and a reader row. Observe both physical outputs continuously on a common clock, with timestamp error at most **0.001 per event**. This is a tighter requirement than in the single-receiver experiment. At a public start $T\ge163$ use initially empty reciprocal links. Each FIRE starting in $[T,T+1.01]$ supplies a simultaneous triple on the opposite row after delay **5.57**. Only this window launches copies. A scheduled copy completes in full. Coupling is confined to the test and cannot create feedback during learning.

Relative to $T$, require exactly one measured FIRE on each row in $[0,7.60]$, both in $(0.001,1)$, with measured difference at most 0.002. Monitor at least from $-0.001$ through 7.601. These measured bounds put both actual FIREs inside the physical launch window. No declaration of a word or person enters this test.

**Clean service.** After a quiet wait, give both matching rows simultaneous triples at $T$. Both fire at the same age $f$ as above. Write $F$ for a local FIRE and $z$ for the arrival from the other cell. Here $z=F+5.57$. FAST lasts one unit and SLOW integrates $b$ until it reaches $D$. Even with an immediate increase from 0.18 to 0.48 at $z$,

$$
0.18(5.57-1)+0.48(0.15)<D .
$$

All three MARKs therefore finish under protection. Since $0.18(5.57-1)+0.48(0.30-0.042)>D$, reopening occurs between $z+0.15$ and $z+0.30$. If the age at reopening is $u$, the remaining excess is bounded by $1.8e^{-au}h(1-u)\le1.8e^{-0.15a}h(0.85)<0.792$. This includes the raw current tails. The two rows remain silent and finish with $b=0.48$.

## 4. Why even extra pulses cannot separate the two changes

Fix any accepted test. On either row write $F$ for its actual FIRE and $z$ for its incoming triple. The observed gap gives a true FIRE gap at most 0.004. Hence $5.566\le z-F\le5.574$. No next FIRE through $z+0.99$ can escape the observation window.

**Protection.** If the row had reopened by $z+0.042$, it would be READY until $z+0.99$ unless it fired again. The three remaining currents alone would give excess at least $1.8e^{-0.042a}h(0.948)>0.9398$. This forces a FIRE and contradicts silence. Thus SLOW has lasted at least 4.608 units and

$$
b(F)< D/4.608 < 0.199 .
$$

Only the original two uncapped rows can meet this condition.

**A forced quiet interval.** Suppose any raw pulse arrived at $r\in[F+1.255,z)$. Its port also receives the return at $z$, so $r\le z-1$. If its sensor was READY, it completes a MARK by $r+0.042$. If it was busy, the current cycle started with a MARK less than 1.255 earlier, after $F$. This MARK has finished or will finish by $r+0.042$. Either way a full protected MARK is present by $z-0.958$ and the rate is at least 0.28 from then on. This would give a SLOW integral through $z+0.042$ of at least

$$
0.18(4.608)+0.10>D ,
$$

a contradiction. The test therefore establishes that no such arrival occurred. No extra input monitor was assumed.

**All six sensors.** All earlier raw currents end by $F+2.255$. Their MARKs finish before $F+2.30$ and their sensor cycles before $z$. Consequently $b$ is constant from $F+2.30$ to $z$ and $b(z)\le D/3.266<0.281$. The cap cannot truncate the three new MARKs.

At $z$ each READY sensor has excess at most $0.975e^{-(5.566-2.255)/2}<0.187$. This also covers a sensor that returned to rest during the gap. With nominal sensor coefficient $M=0.975/h(0.02)$, the initial excess bound plus $1.003Mh(0.015)$ is below 0.924, while $0.997Mh(0.021)>0.975$. Thus MARK starts between ages 0.015 and 0.021 and lasts at least $0.02/1.003$. Each sensor is in MARK throughout $[z+0.021,z+0.034]$.

The two return dates differ by at most 0.004. Their intervals overlap for at least 0.009. Throughout the intersection all three MARKs on each side contribute, with auxiliary charge at least 0.8. The increase on **each** cell during that same interval is at least

$$
0.009\cdot\frac32\cdot0.8\cdot0.997\cdot50\ln(5/4)>0.120 .
$$

All three ports are occupied until $z+1$ and the shortest sensor cycle lasts more than one unit. No other MARK can occur during the return pulse. The three whole MARKs add exactly 0.30 on each cell. At every later FIRE its rate is at least 0.48, excluding a second successful emission. Two accepted tests must use the same physical pair of FIREs, even for overlapping test windows. Counting reports instead would count copies of the same event.

## 5. What can be transferred?

The two changes occur in the actual cells that received the first contact. The coincidence is a statement about *where and when* the rates increase. Each site can also be stimulated individually. The result gives no atomic transaction, no secrecy for the four signs and no guarantee of availability after interference.

The matched replay changes the physical reader's inputs. A full reproduction of the same currents at the same ports from the same initial conditions reproduces the same dynamics. Likewise, a cooperating witness can give the entire pair to someone else. The assignment of the human beneficiary does not enter the pulse laws. The [personal attribution criterion](beneficiary.md) therefore still gives identical decisions on those two histories, even though the simultaneous physical changes are compulsory. This is a limit of the stated interface. No assumption of personal nontransferability has been made.

## Reproduction

Run in this directory with Python 3.10 or later and the standard library.

~~~sh
python3 -I -B paired_read.py > actual-paired-read.txt
diff -u paired-read-results.txt actual-paired-read.txt
~~~

The script checks the numerical implications by outward-rounded rational enclosures. It enumerates four views and two readers with five incidence choices and two bypass choices per view. Repeated bypass flags on absent signals count as separate settings. The hybrid argument above covers arbitrary finite reader populations and subsequent inputs. The finite checks do not constitute a hardware experiment or a Lean proof.
