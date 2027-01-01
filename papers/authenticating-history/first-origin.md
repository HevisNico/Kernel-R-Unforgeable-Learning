# Did the same object supply all four views?

[First-contact square](first.tex) · [Frame comparison](frame-prism.md) · [Reciprocal reading](paired-read.md) · [Reproduction script](first_origin.py) · [Expected output](first-origin-results.txt)

Two objects give the words **0000** and **0111** at the same time. In one preparation each reader receives a whole word from one object. In a second preparation only the first connections are exchanged. Both readers still see their old words. In the second preparation **neither reader received all four views from one object**.

The question here is whether the physical receivers can retain that difference. For objects $i$, readers $r$ and views $j$ in the order OA, AB, BC, CO, let $\pi_j$ be the actual partial one-to-one connection at the first event. A connection carries one sign $s_{ij}$. Define

$$
E(i,r) \quad\Longleftrightarrow\quad \pi_j(i)=r \quad\text{for every }j .
$$

An undefined value makes the conjunction false. The maps are facts about the preparation. The verifier never receives them.

**Result.** In one batch of $n$ objects, even when all signs coincide, a successful reciprocal reading can imply $E(i,r)$. There are two ways to obtain the extra physical information.

| Physical arrangement | Where the origin first appears | Condition for a clean reading of a complete pair |
| --- | --- | --- |
| An oriented open path of objects with identical circuits | In later R emissions caused by the first pulses | The two end objects supply a signal in every view and the initial links persist through delivery |
| Spaced contact heads with angular selectors | In the active central ports at $0^+$ on both sides | The first raw pulses are delivered and the geometry and calibration bounds hold |

No rank, identifier or private random value is loaded into a cell. In both designs a public spatial asymmetry distinguishes the objects. The [R equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) govern how the currents become a persistent, consumable relation. Neither design identifies the human operating the equipment.

## 1. How much does one view have to distinguish?

First run independent copies of the [paired experiment](paired-read.md) with simultaneous sources and identical link delays. Allow a different bijection in each view. In this section every view is present. Fix the two lists of sign words and assume they are compatible. Write $n_{js}$ for the number of occurrences of sign $s$ in column $j$ on either side.

**Proposition.** The number of compatible sets of four bijections is

$$
\prod_{j,s} n_{js}! .
$$

For a specified pair, $E(i,r)$ is possible exactly when its two words agree. It is forced exactly when they agree and $n_{j,s_{ij}}=1$ for every $j$.

**Proof.** Each column and sign class admits an independent bijection. Equal words allow the designated pair to be fixed in all four bijections and the other assignments to be completed. A repeated sign permits a transposition in that column alone. A singleton forces its assignment. The product counts wirings, which can outnumber the distinct relations $E$. Requiring an indivisible partner across all views instead gives the [whole-word count](frame-prism.md#4-when-is-the-actual-encounter-identifiable).

The ambiguity extends to local cell trajectories. Each active source fires at the same age $f$ and each live relay at $2f+0.334$, before any gain changes. Keeping the same sign at every terminal preserves each current, including the returns. Keep the parameters of each individual cell fixed across the preparations and use the same compatible local event orders. All local states, initial directions and outputs then agree. Once the temporary connections are removed without retaining their endpoints, identical later inputs preserve this equality. This argument allows the parameters to differ between cells.

**A sharp bound for fixed messages.** Suppose each object sends one fixed message per view, independent of the partner, with equal messages producing identical currents at the reader and identical canonical replies. Include timing, rail and every other observable distinction in the message. There is no separate record of the wiring. On $n$ equal words, exact identification for all independent bijections requires at least $n$ distinguishable messages **in each view**. With fewer, transposing two equal messages in that view changes $E$ in a whole-pair preparation while preserving all observations. This holds even with a joint decoder of all four views. A common rank with $n$ values suffices. With equal link delays and only the selected discrete rails transmitted, the constructions below attain this bound for a fixed sign. This is a bound on distinguishable messages in this class, with no claim of minimum cell count.

## 2. A rank computed by R during the first episode

Connect the $n$ objects as an open path with consistently oriented ports. The same path serves all four views. Each circuit has the same wiring and knows the batch size through its number of layers. For the proof only, number the objects $0,\ldots,n-1$ from the left. Keep the path and each actual object–reader connection fixed from the trigger until all its copies have passed. There are no reflections, injections or changes of endpoint during preparation.

Use the birth state and fixed independent 0.3% parameter boxes of [paired-read.md, Section 2](paired-read.md#2-first-contact-and-preparation), including nominal thresholds, exact rest, empty lines, complete canonical copies and one active pulse slot per port. All auxiliary gate cells are fresh. A simultaneous triple gives a unique FIRE at age $f$, where

$$
h(t)=\frac{\ln4}{\ln4-1/2}(e^{-t/2}-e^{-t\ln4}),\qquad
1.8h(f)=0.9,\qquad 0.666573<f<0.666574 .
$$

**Propagation.** For each view use two source cells. Both get A and B at zero. Only the incident sign gets C. The active source fires at $f$ and the other is silent. The two mutually exclusive outputs share a line called layer zero. Keep the sign outputs separately as well.

For each $\ell=1,\ldots,n-1$, a fresh cell takes a simultaneous triple from the left neighbour's previous rightward layer. A second cell does the reverse for leftward propagation. Missing neighbours supply nothing. Thus the two layer-$\ell$ signals at $i$ exist exactly when there is a source at $i-\ell$ and at $i+\ell$, respectively, with out-of-range indices absent. This follows by induction. A silent local source does not interrupt a wave passing through another layer.

**Selection.** Give each object a fresh gate for every $(j,k,s)$ with $0\le k<n$. For view $j$ wire its three inputs as follows.

| Port | Required pulse |
| --- | --- |
| A | Layer $k$ from the left |
| B | Layer $n-1-k$ from the right |
| C | The local sign $s$ |

Distance zero uses the local layer zero. All three are needed. Consequently a firing gate imposes

$$
 k\le i,\qquad n-1-k\le n-1-i,\qquad\text{hence}\quad k=i .
$$

At $k=i$ the two origins are precisely the end objects. If both ends and the local sign are present, that gate fires. A missing end signal can suppress an entire view. It can never select an incorrect rank. Reversing the orientation everywhere simply permutes the ranks. Closing the path into a ring with all signs present would supply every distance on both sides, destroying the selection.

**Timing.** For each hop choose a common delay for the three copies in

$$
[2-f,\ 2-f+0.003/n].
$$

For a gate input taken from layer $\ell$, add $2(n-1-\ell)$ to a delay in this same interval. The local sign uses $\ell=0$. Each existing input has passed through $\ell+1$ firing cells and $\ell+1$ delays. All arrivals therefore lie in $[S,S+0.003]$ with $S=2n$. For $n\le32$ the entire rational interval $[1.33343,1.33351]$ works for the basic delay. For larger $n$ one can bracket $f$ by bisection. The timing tolerance decreases with $n$.

At most two inputs give excess at most $1.5h(1)<0.9$ and expire before ERROR. For three, $h$ is increasing through age one. Comparing with the earliest and latest arrivals gives $S+f\le g\le S+f+0.003$, so $0.666<g-S<0.670$. All MARKs finish first and all ERRORs are protected. The label is computed **after** propagation. Identical initial port currents can still have identical local right derivatives at zero.

**Transmission.** Use the emitting gate as the source in the paired experiment. The actual view link preserves $(k,s)$ on the way to a dedicated reader relay, which gets a triple at $g+0.334$ and fires at $Y=g+0.334+f$. The relay sends its output back along that view. No circuit is told which other body is attached. For each device use the rows of Section 4. Each object uses $8+8(n-1)+8n+16n=32n$ cells, each reader $8n+16n=24n$. These counts exclude links, clocks and monitoring.

The path is a public source of asymmetry. The role of topology and labelled ports in anonymous networks has a long history, including [Yamashita and Kameda, Section 3](https://www2.cs.sfu.ca/~tiko/publications/anonyPt1.pdf) and [Fusco and Pelc, Section 2](https://arxiv.org/abs/1508.01300). Here the additional steps are the R timing calculation and the persistence of the four physical connections in a later reading.

## 3. A rank already present in the first direction

There is a second way to supply the same rows. It removes the need to hold the partner connection while a rank is computed. It requires a spatial measurement at the trigger. Use the same cell initialization, fixed parameter boxes and pulse assumptions as in Section 2.

Place $n$ contact heads of unit minimum centre spacing on a line. At the trigger their centres lie in $[0,n-1/2]$. Each head belongs to one object and has four sockets. An actual reader terminal is present at the other side of a connected socket. Different views may lead to different readers, subject to the same partial one-to-one condition per view. Heads and terminals may be moved after the first inputs have been delivered.

Use a public point reference at perpendicular height $H>0$ above coordinate zero. In the ideal ray model a head at $x$ sees an angle with $H\tan\theta=x$, using a common orientation. At each end of a connected socket a calibrated selector measures the projected coordinate $z$ with $|z-x|\le1/8$, including any terminal displacement. Fixed angular sectors route to rail $k$ when

$$
 k-\tfrac14 \ \le z < k+\tfrac34 .
$$

This describes an ideal input transducer. It requires a visible reference, parallel frames, correct sign routing and one canonical input per active terminal. The laws of R alone do not supply these conditions.

**Why all selectors agree.** Sort the centres as $x_0<\cdots<x_{n-1}$. The $i$ gaps on the left imply $x_i\ge i$. The $n-1-i$ gaps on the right imply $x_i\le i+1/2$. Every projected measurement at this head therefore lies in

$$
 [i-1/8,\ i+5/8]\ \subset\ [i-1/4,\ i+3/4).
$$

Even independent errors leave a margin of at least $1/8$ to both boundaries. This derives the same index on all four views and both terminals from spacing. No comparison of two stored identities is needed.

Both devices have source cells $(j,k,s)$ and all get A and B at zero. A connected socket activates C on the selected source on each side at zero. No other C is supplied. Relative to the common A and B stimulation, each device has

$$
 \dot m_{C,j,k,s}(0^+)=(\ln4)M_{C,j,k,s}
   \mathbf 1\{\text{this terminal receives }(j,k,s)\}.
$$

Thus it is the **support of the central derivatives** that carries the origin, even across fabrication variations. The charges themselves are continuous. The selectors must route the actual first event and the pulses must complete. There is no later choice of destination. Each endpoint now works locally, with $S=0$ and its own source FIRE at $f$. It has $8n+16n=24n$ cells. In this version the first event is a joint physical input. The reciprocal connection is made only at the later test.

## 4. Writing and consuming the relation

On each body use one R row per $(k,w)$, where $w$ is a four-bit word. **All** rows receive C at $S+2+16j$ for each view. Only rows with the incident $k$ and $w_j=s$ receive the two outer copies for that view.

| Version | A on both devices | B on both devices |
| --- | --- | --- |
| Path | $g+1.334+16j$ | $Y+0.334+16j$ |
| Angular | $f+1.334+16j$ | $f+1.334+16j$ |

On view 3 only, give the selected rows one extra C at their B date plus 2.30. In the path version this is a separate copy of the relay output. At $S+66+16a$ for $a=0,\ldots,5$, give every row C and then A and B independently 0.50 to 0.52 later. Preparation ends at $S+162$. No other inputs are present during preparation. The original links are removed.

In the opening example, the readers would receive the following rank sequences. In both preparations the readers' sign words remain 0000 and 0111, respectively.

| Connections | First reader | Second reader | Complete reader rows |
| --- | --- | --- | --- |
| All four stay together | 0000 | 1111 | $(0,0000)$ and $(1,0111)$ |
| First view exchanged | 1000 | 0111 | None |

**Bounds for the modified schedule.** Relative to the public C, A is in $(0,0.004)$ and B in $(0,0.005)$. The extra C is in $(2.30,2.305)$. Here are the changes needed to the [row calculation](paired-read.md#which-rows-survive). Write $\epsilon=0.0005$, $G=1.2e^{0.6}$, $U=0.3e^{0.6}$ and $D=\ln(5/2)$.

* A full match at birth gains fires between 0.60 and 0.72 since $\epsilon+1.8h(0.60)<0.9<1.8h(0.715)$. MARKs finish by age $0.005+0.042$. ERRORs start after 1.095 and finish by $0.005+1.255$, under protection. The minimum protected duration is greater than 1.83.
* At the first missing match the excess is at most $\epsilon+1.5h(1)<0.837$. A full exposed ERROR raises the central gain to $G$. A silent ordinary slot leaves residual at most $0.9e^{-(15-0.005)/2}<\epsilon$. A firing row reopens at rest. A high row fires between 0.20 and 0.46 by $\epsilon+(G+2U)h(0.20)<0.9<Gh(0.46)$. Hence its later ordinary MARKs still precede FIRE.
* The extra C, when present, follows a full match in that view. It adds a protected MARK. Even using the loose rate bound 0.28, $0.20+1+D/0.28>2.305+1.255$ protects its entire cycle. Every row that fired reopens by age $0.72+12.5<16$.
* In the six finishing slots a high row fires before the outer arrivals and adds 0.20 per slot until capped. A low row fires between 0.90 and 0.96, after its MARKs, by the [same finishing bounds](recovery.md). Thus a row matching all views has its birth gains and $b=0.18$. Every other row has $b=1.10$.

**Test.** At $T\ge S+163$ connect only homologous physical rows, meaning the same $(k,w)$ on the two bodies. Use the [reciprocal test](paired-read.md#3-a-reciprocal-test-with-no-readout-of-internal-state) unchanged. For example, test all homologous pairs in parallel on separate links, so the operator need not know the row. On a clean test give each row a simultaneous triple at $T$. Each FIRE in $[T,T+1.01]$ gives a triple on its peer after 5.57. Require exactly one measured FIRE per row of the candidate pair in relative $[0,7.60]$, both in $(0.001,1)$, with gap at most 0.002. Monitor with an extra 0.001 on both ends and timestamp error at most 0.001. The ports and monitors must remain bound to the actual cells. Require complete deliveries in a closed population, with no reset, settings write, replacement or rewiring of the test.

**Theorem.** Under those conditions, any accepted reading implies $E(i,r)$, even with arbitrary further admissible pulses after preparation. In a clean test after quiet, simultaneous triples on the two matching rows succeed for every complete pair, subject in the path version to the end signals in Section 2.

**Proof.** The [reciprocal silence argument](paired-read.md#4-why-even-extra-pulses-cannot-separate-the-two-changes) gives $b(F)<0.199$ at each accepted FIRE. Monotonicity excludes every capped row. The surviving object row fixes its actual rank $k=i$ and its signs $w$. A surviving reader row with that same index required an incident pair of pulses on every view with rank $i$. Only object $i$ can supply that rank. Therefore every $\pi_j(i)=r$. This step uses the physical port correspondence. Comparing two unindexed successes would lose it.

Conversely, the complete pair supplies all four matches on both sides under the stated availability conditions. Their two low rows fire together on the clean test and stay silent through the return. For any acceptance the six MARKs overlap for at least 0.009 and each recovery rate increases by exactly 0.30 across the return. The same two FIREs may be reported twice, but no second successful physical reading is possible for that pair. The row argument also excludes an additional partner for either body.

## 5. What the result leaves open

The path distinguishes locations during a finite interaction. The angular construction puts that distinction into the initial directions by changing the physical input. With identical initial currents and identical parameters, the bare local ODE would give identical directions. Neither argument derives a preferred location from a symmetric isolated cell.

The labels can be public. The proof gives no key entropy, and a later batch could reuse the same positions. Consumption concerns a material pair within one protected batch. Consider two histories. Keep the same first witness, acquisition, physical devices, later inputs, verifier randomness and allowed event orders. In the second history the witness hands the devices and all classical data to another operator before the test. The operator's name enters no transition or observation. The acceptance indicators coincide for every such coupling. Thus any nonzero clean acceptance probability carries over to the second operator under identical access. This is the [same distinction as in the original read-once experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/2600a4aa7d27dfcc6ff4f51a79a6931dec1bf092/papers/authenticating-history/read-once.tex#L268-L285). The [operator question](beneficiary.md) requires an observable physical difference between those histories.

## Reproduction

Run in this directory with Python 3.10 or later and the standard library.

~~~sh
python3 -I -B first_origin.py > actual-first-origin.txt
diff -u first-origin-results.txt actual-first-origin.txt
~~~

The script uses outward-rounded rational enclosures for the timing inequalities. It checks all sign multisets through three objects, path propagation with missing sources through eight objects, and all signed partial one-to-one connections of two objects and two readers across four views. The last check isolates the row filter after correct rank delivery. The induction, geometry and hybrid reasoning above extend beyond the enumerated cases. These are model calculations. Physical transduction, routing and timing still require experimental validation.
