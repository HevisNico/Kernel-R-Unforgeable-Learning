# Can four final firing times certify the original physical recipient?

[First angles](first.tex) · [Earlier position measurements](witness-path.md) · [Two writes](random-contact.md) · [Interval checks and simulations](contact_continuity.py) · [Expected output](contact-continuity-results.txt)

An object and a witness meet once. The witness may immediately hand over every portable device and all records. Can a station still limit a later physical effect to the body that supplied the first four velocities?

**Conditional result.** A verifier can do this with a single contact opening, four interleaved pulse trains and no list of identities or positions. Each first angle selects one of two routes for a train. The opening can attenuate the inputs. A loss delays a firing and that delay persists through every later return in the same train. The verifier checks four terminal firings after any prescribed positive number of cycles.

At a tolerance of **0.004** per train, any accepted run excludes a complete interruption longer than **0.002175750** model time units. The bound is independent of the duration of the run. With exact timing the body can move arbitrarily fast along a continuous path. At positive tolerance the station needs a lower bound on the time required to change bodies. We derive it below. The station need never identify anyone by name.

This trades [global observation of trajectories](witness-path.md) for a continuous local physical coupling. Uninterrupted contact is a conclusion at zero tolerance. Locality of the coupling is an assumption. Section 7 explains why there is still no exclusive human key.

![Three pulse trains leave holes. Four overlap. Each firing supplies the next pulse in its own train after a fixed delay.](contact-continuity.svg)

## 1. What must be physical?

Use a finite collection of continuous centre paths $c_i(t)$, always at least $d$ apart. Each body has a circular face of radius $d/2$. Let $p(t)$ be the continuous path of a single opening at the verifier. A face is in range when $\|c_i(t)-p(t)\|\le r$, with $2r<d$. The same bodies exist throughout the run. No substitution by disappearance, merging or entry at the opening is allowed. All positions, controls and apparatus outside the verifier may be shared.

At the registered trigger, require one face in range. Sample the four actual velocities around $p(0)$ at radius $\rho$ with $r+\rho<d/2$. This places all four sites strictly inside that face. Use the signs of successive nonzero velocity dot products as in [the first motion experiment](witness-path.md#first-contact-at-0). In each of OA, AB, BC, CO the incident sign selects one of two physical routes. Split that **incident** pulse immediately. One branch can feed the usual first-sign sensor. The other supplies the selected route of the verifier. The first train starts through the opening at time zero. Waiting for the first sign cell to fire would leave an initial gap outside the proof.

Use local time at the opening. The opening has a common measurable transmission $m(t)\in[0,1]$. It must be zero whenever no face is in range. Arbitrary additional attenuation is allowed even with a face present. On every scheduled triple, at age $0\le u<1$, the current sent to each main input and its corresponding sensor is

$$
m(t)\,a e^{-au},\qquad a=\log 4 .
$$

This is an **added analogue input transducer** in front of the [nominal R equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md). A pulse keeps its original age even if the opening closes and reopens. The ordinary reference routing uses complete pulses. The attenuator needs separate physical validation, including the claim that an empty opening has zero transmission. The verifier protects its routes, cells, clock and local actuator. Only the single launch and the prescribed feedback supply current. No other input, amplification, replay, energy injection, storage at the opening, change of settings or restart is allowed there. Arbitrary cooperation and computation are allowed outside this boundary.

## 2. Timing circuit

Write $k=1/2$, $\lambda=a-k$ and

$$
h(t)=\frac{a}{\lambda}(e^{-kt}-e^{-at}),\qquad
h(f)=1/2,\qquad f=0.66657325088078\ldots
$$

One simultaneous pulse on each of the three ports is a triple. The nominal gains sum to 1.8, so a full triple from rest reaches the firing threshold at age $f$. Choose feedback delay $D=1.95$, period $P=D+f$ and spacing $H=P/4$. For each view $j=0,1,2,3$ use two prepared cells, one per sign. The incident route supplies a triple through the opening to the selected cell at $jH$. Each FIRE of that cell supplies another triple to itself through the opening after $D$. Only the selected cell can start.

Fix $N\ge1$ before the trigger. Keep the two sign routes distinguishable at the station. Require the selected route of each view to reach its $N$th FIRE within the following interval, with the other route silent.

$$
t_j^0=jH+(N-1)P+f,\qquad t_j^0\le T_j\le t_j^0+E,
\qquad 0\le E\le0.004 .
$$

The reference start is the physical trigger. Count firings locally. A date without a count could belong to an earlier cycle. There is no need to store intermediate dates. A missing terminal firing means refusal. At full transmission all four selected trains meet their deadlines exactly, by the calculation below. The last qualified event is $T_3$. Direct the one local action at that event, with the delivery guard in Section 5. Residual pulses on other routes need not have vanished. The output is enabled once by the station.

**A version without counters.** Use a chain of $N$ fresh birth cells on each sign route, each sending its only triple onward after $D$ instead of back to itself. Observe only the last cell of each chain. This needs $8N$ cells and no preparation. The same timings and proofs apply. The feedback version uses eight cells, four active, plus the counts.

### Public preparation for feedback

With feedback off, start all eight cells at nominal birth and rest. At preparation times 0, 14 and 28 give each cell a triple and another triple 1.26 later. Then wait until time 42 or later before contact. The first triple fires at $f$. Its sensors reset by 1.25. The extra three MARKs occur in FAST and add 0.30 to the recovery rate in each round. The rates become 0.38, 0.68 and 0.98. Every late sensor phase ends by 2.51, before even the earliest reopening at $f+C$, where

$$
C=1+\log(5/2)/0.98=1.9349905427\ldots<D .
$$

The slowest recovery, even at rate 0.08, finishes before the next round. All gains stay at birth. As in [the two-write preparation](random-contact.md#2-public-preparation-from-birth), the nominal work bound below 250 keeps the energy gate open. Attenuation respects the same pointwise limits on input, sensor drain and actuation.

## 3. Why lost time cannot be recovered

During a successful pulse of age $u$, up to its FIRE, let $y=(q-0.1)/1.8$. Starting at rest at time $t_0$,

$$
y(u)=\int_0^u a e^{-av}e^{-k(u-v)}m(t_0+v)\,dv\le h(u).
$$

The first firing age $\ell$ therefore satisfies $f\le\ell\le1$. If the pulse fails, charge thereafter relaxes and there is no descendant. We count the first threshold hit from below and refuse unresolved contacts. The strict bounds below also give a conservative decision if a tangency convention is left open.

**Recovery under arbitrary clipping.** Before MARK each sensor has the same normalized convolution as the main charge. MARK begins when $y=h(0.02)<0.028$. Because $y'\le a$, that crossing precedes FIRE by more than 0.34. All three MARKs finish before FIRE. ERROR starts at least 1.10 after MARK began, after the firing, and ends no later than 1.25 after FIRE. Closure lasts $C>1.25$. Thus the gains and rate remain fixed. Sensors reset before the next arrival. Reopening occurs at exact main rest before that arrival. This induction excludes a faster later response caused by an earlier partial input.

Let $\delta_{j,n}=\ell_{j,n}-f$. Every term is nonnegative, and the next arrival follows the actual preceding FIRE. Hence

$$
T_j-t_j^0=\sum_{n=1}^{N}\delta_{j,n}\le E .
$$

All intermediate arrival shifts also lie in $[0,E]$. Ordered by clean start time, the actual integration intervals overlap their successors by at least

$$
f-H-E\ge0.0084299381\ldots
$$

They cover the whole interval from the incident pulse to $T_3$. This is why the phase offsets matter. In the same fixed-period family, any three phases leave a cyclic interval at least $P/3-f>0.2056178$ long with no integration before FIRE. On a clean interior cycle, closing the opening only there alters no firing time. Every still-active pulse has already fired and its sensors are past MARK. The minimum of four here concerns this period and these cells.

**Total loss.** The missing weighted charge at firing equals $h(\ell)-h(f)$. The smallest kernel weight is $a e^{-a\ell}$. Thus the integral of $1-m$ over one integration is at most

$$
M(\ell)=\frac{e^{a\ell}}{a}(h(\ell)-1/2)
=\frac{e^{\lambda\ell}-1}{\lambda}-\frac{e^{a\ell}}{2a}.
$$

Here $M(f)=0$ and $M''(t)=e^{\lambda t}(\lambda-\tfrac a2 e^{kt})<0$ for $t\ge f$. Consequently $M(\ell)\le M'(f)(\ell-f)$, where $M'(f)=1-e^{af}/(4a)<0.54564$. Sum over the covering intervals. For any accepted run,

$$
\int_0^{T_3}(1-m(t))\,dt\le 4E\,M'(f)<0.008731.
$$

For $E=0$ the integral vanishes. The times at which some face is in range form a finite union of closed sets. Any uncovered time would give an uncovered relative interval of positive length. The sets are disjoint, so by connectedness the same face is in range throughout. There is no speed bound in this exact-time conclusion.

## 4. A sharp bound on one complete interruption

Total loss counts many small outages. A change of body requires a **contiguous** interval with no face present. Define $G(E)$ by

$$
\frac{a}{\lambda}e^{-\lambda f}(1-e^{-\lambda G(E)})
=e^{k(f+E)}\left(h(f+E)-1/2\right).
$$

The left side increases from zero. The right side increases in $E$ in the stated range. The [rational enclosures](contact_continuity.py) give

$$
0.0021757493450<G(0.004)<0.0021757493453.
$$

**Theorem.** No interval with zero transmission before the decision can be longer than $G(E)$. For every $0<g<G(E)$ there is an accepted run with an interruption of length $g$. Thus the bound is a supremum.

**One integration.** Suppose a blank of length $g$ starts at age $u$, with $u+g\le\ell$. Before firing, $y(u)\le\min(h(u),1/2)$. Multiply the missing charge at age $\ell$ by $e^{k\ell}$. Discarding all losses after the blank gives

$$
e^{k\ell}(h(\ell)-1/2)
\ \ge\
\frac{a}{\lambda}(1-e^{-\lambda(u+g)})
-e^{ku}\min(h(u),1/2).
$$

For $u\le f$ the right side equals $(a/\lambda)e^{-\lambda u}(1-e^{-\lambda g})$ and decreases with $u$. For $u\ge f$ its derivative is

$$
e^{ku}\left(a e^{-au-\lambda g}-k/2\right)>0
$$

because $u+g\le1$ and $a/4>k/2$. Evaluating at $f$ therefore gives a lower bound, even if $f+g>\ell$. The left side increases with $\ell$ up to one, since its derivative is $e^{k\ell}(a e^{-a\ell}-k/2)>0$. Now use $\ell\le f+E$ to obtain $g\le G(E)$.

**Across integrations.** Any subinterval of length below the minimum overlap lies in a single integration. Indeed, take the last start no later than its left endpoint. If there is a next start, the chosen integration extends beyond that next start by at least the minimum overlap. If there is none, it covers the remainder. Because $G(E)$ is smaller than the overlap, any longer outage contains a subinterval contradicting the one-integration bound.

**Sharpness.** Keep every earlier firing clean. In the last integration alone, turn off transmission at age $u$ just below $f$ for length $g<G(E)$ and transmit fully otherwise. There is no firing before or inside the blank. At $f+E$, the unconstrained charge would exceed threshold for $u$ sufficiently close to $f$, by the defining equation and continuity. Indeed $G(E)<E$ for $E>0$, since losing the entire interval from $f$ to $f+E$ would leave the charge below threshold by decay. Thus the last FIRE occurs in time. The other three terminal responses already occurred.

| Blank starting at age $f-0.00001$ | Terminal delay | Decision at $E=0.004$ |
| ---: | ---: | --- |
| 0.002175 | 0.00399865 to 0.00399866 | Accept |
| 0.002176 | 0.00400049 to 0.00400050 | Refuse |

## 5. From a timing inequality to the recipient

For positive tolerance suppose every centre has speed at most $v$ and the opening speed at most $w$. When one face is in range, every other centre is at least $d-r$ from the opening. To approach within $r$, another face needs a time of at least

$$
S=\frac{d-2r}{v+w}.
$$

Take $S=\infty$ when both speeds vanish. If the recipient ever changes, take the last instant with the original face before the first arrival of any other face. The intervening open interval is empty and has length at least $S$. Consequently a sufficient design condition is

$$
\boxed{S>G(E).}
$$

The terminal FIRE requires transmitted current arbitrarily close on its left. Without it the positive excess charge would be decaying. By closedness a face is in range at that actual FIRE, and the inequality forces it to be the original one. This argument allows the original face to leave and return briefly. It also permits any exchange of portable devices.

The geometric time is attainable. Place centres at $0,d$ and the opening at $r$ on one line. Move both centres left at speed $v$ and the opening right at $w$ until it reaches the near edge of the second range. Hold the geometry before and after the move. For $S<G(E)$ the last blank construction admits this change in the Lipschitz model. For example, with $r,v>0$ the two centres can initially translate together a short distance to the right and back, within the range of the first face and well before the final move. The four initial velocities can then be equal and nonzero. All four initial products are positive. The strict design rule avoids relying on the exact threshold convention at equality.

**Delivery.** For an effect of radius $b$ with aiming error $\eta$, completed within time $\tau$ of the actual final FIRE, require $r+b+\eta+(v+w)\tau<d/2$. Direct delivery without redirection then places the entire effect inside the original face. Include verification latency in $\tau$. Waiting until a nominal deadline without budgeting the extra motion would leave a gap in the guarantee.

**Clock errors.** The proof uses a bound on the true terminal delay. If the observed delay relative to the registered trigger has absolute error at most $\xi$, an upper cutoff $E-\xi$ implies the required bound and admits every clean run when $2\xi\le E$. Use actual ordinal firing events. Fixed exact delays and nominal cell constants are assumed. Unmodelled systematic timing variation can accumulate with $N$.

## 6. Keeping the random part of the encounter

The four trains have a deterministic safety role. A separate pair per view can retain a continuous fluctuation of the [same first contact](random-contact.md). Split each incident sign also to the ordinary two-source circuit. The active source fires at $f$. Add one unit of fixed delay before the short and long routes of the two-write experiment. Its release is therefore at $f+1$. The opening modulates only the four timing trains. For this section require the stated short and long routes and the same two memory endpoints through the last echo. These memory cells may have arbitrary subsequent admissible inputs.

**A write that finishes after control changes.** Use time relative to that delayed release. At 13.57 all incoming pulses have expired. Allow full control of all three input ports on both memory cells from that time, even while the second write is still pending. No settings change, blocked time, reset or destruction is allowed. Then **the pair of port 1 gains throughout $[13.82,14.85]$ is fixed** by the two actual gaps, for every such continuation.

To see this, the second firing times $F_i$ lie in $(11.945,11.965)$. The last echo expires before 13.565. The recovery rate is capped, fixing reopening at $R_i=F_i+1+\log(5/2)/1.10>13.77799$. Charge at reopening is 0.1. Even three simultaneous inputs at maximum gains cannot cause another FIRE by 13.82, since

$$
3\cdot4\log(4)(13.82-13.77799)<0.9 .
$$

The active echo sensor completes ERROR at $F_{\mathrm{peer}}+1.85$ between 13.795 and 13.815. Its phase evolution is independent of new current. The energy gate stays open by the same work bound. A subsequent ERROR on this port must wait at least another 1.08 units after that completion. Thus neither the exposed part of this write nor the resulting gains can change on the claimed interval.

For $N=6$ the terminal decision relative to release lies in

$$
[3H+5P-1,\ 3H+5P-1+E]\subset(14.045,14.050).
$$

The gains then have exactly the values derived in [the two-write calculation](random-contact.md#3-what-the-pair-writes), even under those extra inputs. This is a guarantee about physical state. Reading those values directly would require a calibrated gain monitor. The later common probe of the earlier experiment still requires its own quiet preparation. The stochastic delay law is an extra source assumption. The timing proof above holds for every realization and does not rely on secret noise.

## 7. What did we certify?

The observable distinction is a lost amount of input charge when a **different physical body** has to enter an empty opening. No identifying number, private random sample or preserved device is needed for that distinction. The cost is a verifier with a trusted, continuously coupled opening, restricted inputs and local delivery. If a surrogate can keep the opening transmitting during a change of recipient, the geometric inference no longer follows. If the measured face is a detachable plate, the conclusion tracks the plate.

For the strict question about a **person giving an order**, keep the original body at the opening throughout. Compare the same physical run when the witness acts autonomously and when the witness willingly performs the same actions for another person. The four delays, the stochastic writes and the local delivery can agree exactly. Every decision based on them then agrees. A copyable result can also be passed on after receipt. The [control](beneficiary.md#4-application-to-the-first-witness) and [receipt](receipt.md) distinctions still apply. The circuit certifies a local recipient under the stated assumptions. It establishes neither a personal secret nor exclusive authorship of the decision.

## Reproduction and context

From this directory run

~~~sh
python3 -I -B contact_continuity.py --cell > actual-continuity.txt
diff -u contact-continuity-results.txt actual-continuity.txt
~~~

Python 3.10+ suffices for the rational bounds without the option. The full run uses NumPy and SciPy. It subclasses the [repository simulator](../../learning-manufacture/dichotomy/read-at-entry/cell.py) only to attenuate incoming current, splitting integration at the opening transitions. It checks the public preparation, feedback and serial schedules, the two close boundary cases, accumulated delay and a missing pulse. On the unmodified simulator it also runs twenty trials of Section 6 with either no new input or an immediate triple on both cells. The inequalities establish the statements for the other admitted inputs. These are mathematical and numerical checks, with no hardware or Lean validation claimed.

For context, [Lazar (2005)](https://doi.org/10.1016/j.neucom.2004.10.034) studies time encoding with integrate-and-fire neurons. [PR 175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/175) studies recurrent schedules and the effect of closure on the remaining current. Here the quantity bounded from terminal times is the longest complete interruption of a common input.
