# Can a first contact retain a continuous random event?

[First angles](first.tex) · [Crossed echoes](silent-contact.md) · [Fluctuating links in PR 175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e921815e3cb5d98f56ace307e89c4a38ed093451/papers/recursive-timing/punctuation.tex#L161-L231) · [Checks](random_contact.py) · [Results](random-contact-results.txt)

**One pair of ordinary R cells can retain both the first sign and a later, continuously varying delay from the same launch.** One common probe after arbitrary rest recovers both in the ideal model. If the reader sees only the absolute gap between the two responses, it still recovers the signed delay relative to the first angle. Even the complete sequence of unordered acquisition times can leave the direction of that relation undecided.

Take two runs with the same first sign. The same side fires first in both pairs in one run. In the other run the second order reverses. At acquisition the two unordered gaps are 0.010 and 0.005 in both runs. At readout the gaps are **0.041591** and **0.013860**. Removing either crossed write makes this distinction disappear.

![Two histories with identical unordered times. The restart distinguishes the order of the second pair relative to the first.](random-contact.svg)

The result concerns the physical history of a pair. It requires a stochastic law on propagation. Under a continuous law, two independent runs almost surely leave different ideal readings. Handing over the original pair preserves its actual reading.

## 1. One release per angle

Use the four incident signs of the [first-contact square](first.tex), in order OA, AB, BC, CO. Write each sign as $s\in\{-1,+1\}$ according to the active source in the [two-source circuit](silent-contact.md#1-from-the-first-motion-to-a-silent-write). The choice of central port occurs at the registered $0^+$. Only the selected source fires. Below, time zero is **that source firing**, a positive latency after the incident pulse. Repeat the following circuit independently in space for each view. There is no assumption of independence between the four angles.

Call the two memory positions A and B. Use port numbers 0, 1, 2 in [the simulator](../../learning-manufacture/dichotomy/read-at-entry/cell.py). Both cells start the acquisition at rest with the same public settings from Section 2. Each source has four fixed outgoing routes to port 2. Only its own firing can launch those copies.

| Arrivals from that one firing | A | B |
| --- | ---: | ---: |
| Short routes selected by the first sign | $1-0.005s$ | $1+0.005s$ |
| Long routes with propagation fluctuations | $11.3+U$ | $11.3+V$ |

Here $U,V\in[-0.005,0.005]$. Each memory firing sends one copy to port 1 on the opposite side after $d=0.600$. There is no other feedback. Keep the two physical endpoints connected throughout acquisition. At time 16 every pulse has expired and the gains have stopped changing. Disconnect the echo links. At any $16+W$ with $W\ge 0$, send the same probe to port 1 on both sides. Measure the two first firing times. No named lookup table, private parameter or second release by the witness is used.

The launch, timing tolerances, fixed routes, same endpoints and absence of other inputs are experimental conditions. In particular, keeping a pair connected is a physical assumption. A timing record alone does not establish that the pairing survived.

## 2. Public preparation from birth

Start each memory cell with gains $(0.3,1.2,0.3)$, recovery rate $b=0.08$, energy 100 and the nominal [cell laws](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md). Keep outgoing links off. In preparation time give single pulses at 0, 10, 20, 30 on ports 2, 2, 2, 1 respectively. At each $t=50+14i$ for $0\le i\le10$ give a pulse on port 2 and one on port 0 at $t+1$. Thereafter wait at rest. The check places the source firing at preparation time 210.

For $a=\log 4$ put

$$
h(u)=\frac{a}{a-1/2}(e^{-u/2}-e^{-au}),\qquad
g h(L(g))=0.9 .
$$

An admitted unit pulse from rest produces excess charge $g h(u)$ until firing or expiry. The function increases on $[0,1]$. Each of the four isolated pulses misses because the excess is at most $0.9e^{-9/2}+1.2h(1)<0.9$. Each exposes its entire late window and raises its log gain by 0.6. Thus port 2 reaches $P=0.3e^{1.8}$ and port 1 reaches $G=1.2e^{0.6}$.

Each subsequent port 2 pulse fires at an age in $(0.65,0.66)$, even allowing $0.9e^{-19/2}$ residual excess at the first one. Port 0 arrives in FAST. Its early sensor increases the rate by 0.10 up to the cap. Both late windows end by $t+2.25$, before even the earliest reopening at $t+0.65+C$, where

$$
C=1+\log(5/2)/1.10=1.8329915744\ldots
$$

Even recovery at rate 0.08 takes less than 13 units from firing. Thus all eleven cycles start with ports available, and at acquisition the gains are $(0.3,G,P)$ and $b=1.10$. The energy gate stays open. For example, in the simulator's energy equation each raw pulse is bounded by 1.39, sensor amplification by 37 and every gain by 4. Per port the sensor cost is below 52, the gain cost below 8 and the rate cost below 6. With main charge cost below 17 the total drain is below 250, so at energy 75 the restoring term dominates.

## 3. What the pair writes

Let $p=0.010$ and $x=V-U$. The two firing gaps B minus A are $ps$ and $x$. Indeed both cells receive each launch from rest on port 2, fire with latency $L(P)$ and protect that port's late window. Its gain stays fixed.

Consider one pair with signed gap $q$. The echo reaches A at age $d+q$ after A fires, always during closure. It expires before reopening. Its sensor has age $C-d-q$ at reopening, strictly between 1.22 and 1.25. The rate is already at its cap. Integration of the exposed tail of the port 1 sensor gives the following increment in **log gain** at A, with $-q$ at B, just as in [the echo integral of PR 175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e921815e3cb5d98f56ace307e89c4a38ed093451/papers/recursive-timing/punctuation.tex#L207-L230).

$$
\lambda=\log(4)/0.15,\qquad
w(q)=0.2\left(e^{\lambda(d+1.25-C+q)}-1\right).
$$

For every $|q|\le p$, $0.01338<w(q)<0.05671$. Both sides change on each exposure. Port 1 remains below its cap. All pulses and sensor changes of a pair finish within 2.53 of its later input. Energy can continue to relax above the gate threshold. The first pair cannot affect the second firing dates. The second pair finishes before time 16. The retained gains are exactly

$$
g_A=G e^{w(ps)+w(x)},\qquad
g_B=G e^{w(-ps)+w(-x)} .
$$

In particular both contributions are made by the same cells. Suppressing either pair of echoes leaves an unordered gain pair invariant under $x\mapsto -x$. With both present, exchanging the second arrival times alone changes that pair for every $x\ne0$.

## 4. One read recovers a real number

Let $z=sx$ denote the actual second gap in coordinates fixed by the first sign. For $-p\le z\le p$ put

$$
g_+(z)=G e^{w(p)+w(z)},\qquad
g_-(z)=G e^{w(-p)+w(-z)},\qquad
\Gamma(z)=L(g_-(z))-L(g_+(z)).
$$

**Theorem.** If $T_A,T_B$ are the probe response times, then

$$
T_B-T_A=s\Gamma(z),\qquad
\Gamma(-p)=0,\qquad
2.2<\Gamma'(z)<3.5 .
$$

Consequently the unordered read recovers $z$ uniquely. With the two positions distinguished the order gives $s$ and hence $x=sz$, except for the single tie $z=-p$. This recovers the delay difference. The common shift of the two long arrivals is absent from the gain formula.

**Proof.** The assignment of $g_+$ and $g_-$ to the two positions is fixed by $s$. They coincide at $z=-p$. A probe from rest on port 1 fires before its own late window. Differentiating $g h(L)=0.9$ with respect to $\log g$ gives $-0.9/(g h'(L))$. Thus

$$
\Gamma'(z)=
\frac{0.9 w'(-z)}{g_-(z) h'(L(g_-(z)))}
+\frac{0.9 w'(z)}{g_+(z) h'(L(g_+(z)))} .
$$

Over the full interval, $1.96<w'<2.38$, $2.24<g_\pm<2.45$, $0.37<L<0.44$ and $0.55<h'(L)<0.65$. Substitution gives both bounds. The [rational checks](random_contact.py) enclose these functions over the interval by monotonicity and bound the exponential tails. This establishes strict increase independently of the numerical simulation.

**Finite resolution.** The boundary between relative orientations is at $\Gamma(0)=0.027725831\ldots$ on the gap scale. On $0.001\le |x|\le0.009$, $\Gamma(z)$ and $|\Gamma(z)-\Gamma(0)|$ both exceed 0.0022. An error at most 0.001 on **each** response time preserves the first sign and the sign of $z$ with threshold 0.027725831. This allows timestamp error at the read. The derivation uses the nominal cells and specified acquisition delays.

For independent uniform $U,V$ the absolute difference has tail $(1-t/p)^2$ on $[0,p]$. An exact guard on that interval of accepted $|x|$ retains $4/5$ of runs per view and $256/625$ for four independent pairs. If an anonymous acquisition monitor has per-time error at most 0.00025, accepting reported gaps in $[0.0015,0.0085]$ suffices. Every true gap in $[0.002,0.008]$ passes, giving retention at least $3/5$ per view. Conditional fairness below requires the monitor and selection law to respect the same interchange symmetry.

## 5. Where the randomness enters

Fix the public past and even give the observer the four first signs. In each view let the public acquisition record contain the two unordered arrival pairs, firing pairs and echo arrival pairs up to rest, with multiplicity. There is no persistent tag connecting a position in one pair to a position in another. No gain, labelled current, path log or later probe is included. This record reveals $(U+V,|x|)$ exactly. Exchanging $U,V$ preserves **every** listed observation and sends $z$ to $-z$.

Assume that, conditional on the past and signs, the joint law is invariant under swapping the two long delays in **each view separately**, and ties have probability zero. The 16 possible relative sign vectors then have equal conditional probability given the whole record. For any event defined by the record the swaps preserve that event and act transitively on the 16 vectors. Their joint masses on that event must agree. This proof includes dependencies between magnitudes across views. A symmetry that exchanges all four pairs at once only guarantees the corresponding two-way symmetry.

There are three different precision statements.

* If the conditional law of $x$ before observing the dates has no atoms, independent repetitions at the same first sign almost surely have distinct ideal gaps, by strict increase. At finite resolution nearby outcomes can coincide. A non-atomic distribution on the pair $(U,V)$ alone would not suffice.
* Once the anonymous dates are known, the four relative signs give exactly **four bits** under the stated symmetry. Even the exact vector of real relative gaps can then be guessed with probability $1/16$, since the four magnitudes are known. Revealing the directed delays removes this uncertainty.
* The circuit can be read after rest. It provides no one-use guarantee. With the echo links disconnected the probe protects its own late window, so the gains still permit another probe after recovery.

### Can it be fresh at the mathematical instant of contact?

Here is an explicit stochastic input model. Start two independent standard Brownian motions at zero on release. During their first unit of travel, let each long route acquire an offset $p(\Phi(B_1)-1/2)$, where $\Phi$ is the standard normal distribution function. This causal rule gives the independent uniform offsets above, long before either copy arrives. It is an added model of noisy propagation and calibrated delay control. The deterministic cell equations supply the conversion into lasting gains. No experiment here establishes that actual links have this noise law, or excludes a prearranged sequence with the same observed statistics.

A new random bit at the literal $0^+$ requires care. Even if this noise starts at the incident pulse, fix the entire initial condition and let all later states be adapted to those Brownian paths. An event $E$ measurable in every initial positive time window is independent of every vector of increments $(B_{t_i}-B_u)_i$ for $0<u<\min_i t_i$. By continuity and bounded continuous tests, let $u$ decrease to zero. Then $E$ is independent of every finite collection of path values, hence of the whole path and itself. Thus $\Pr(E)\in\{0,1\}$. This is [Blumenthal's zero–one law](https://doi.org/10.2307/1992961) in this setting, with a [Brownian formulation](https://www.stat.berkeley.edu/users/aldous/205B/bmbook.pdf#page=43). A random mark already present at the trigger would require its own physical law. In our experiment the first angle fixes the coordinate at entry and the fluctuation develops over positive time.

## 6. A separate criterion for the original fluctuating links

The [recurrent pair in PR 175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e921815e3cb5d98f56ace307e89c4a38ed093451/papers/recursive-timing/punctuation.tex#L254-L299) also gives an exact way to test how much randomness an anonymous record requires. Here the two directed ordinary delays at return $n$ are $11.3+0.005r_n$ and $11.3+0.005s_n$ with signs in $\{-1,1\}$. Use its simultaneous launch and work within its valid recurrence range. This is a separate circuit from Sections 1–5.

Write $Y_0=0$ and $\Delta Y_n=(-1)^n(r_n-s_n)/2$. The full anonymous record fixes $H_n=|Y_n|$ from the gap and $r_n+s_n$ from the mean advance. An excursion starts on leaving zero and includes the step returning to zero, if present. Its unknown sign $\sigma_e$ satisfies $Y_n=\sigma_e H_n$ inside it. Put

$$
b_e=\sum_{n\in e}(-1)^n(H_n-H_{n-1}).
$$

This integer counts a signed imbalance and is unrelated to the cell recovery rate. Say the **pairs** are exchangeable in time if every permutation of the rounds has the same joint law, conditional on the public past. Directional bias, dependence within a pair and sampling without replacement are allowed.

**Criterion.** For two distinct excursions $i,j$ and a fixed record, $\sigma_i\sigma_j$ is fair for **every** such law giving the record positive probability if and only if $b_i b_j=0$.

**Proof.** The record and excursion signs specify all pairs, including the equal signs on flat steps. Inside $e$ the number of $(+,-)$ minus the number of $(-,+)$ is $\sigma_e b_e$. Reflecting a balanced excursion preserves all four pair counts, preserves the record and reverses the requested relation if it is one of the chosen excursions. A permutation of rounds realizes this change, so the probabilities match.

Conversely, among compatible histories maximize the total imbalance. Every excursion can be reflected separately, so the maximum is $\sum_e|b_e|$. Take the uniform law on permutations of a maximizing history. Conditional on the record every nonzero $b_e$ forces $\sigma_e$ to equal its sign. If both selected imbalances are nonzero the product is fixed. This proves necessity. The criterion concerns the latent relation. Whether the gains reveal it requires checking the actual writes and saturation.

In particular the two eight-step excursions in the 22-return example of PR 175 are both balanced. The relation there stays fair under every such law that can produce the example. No numerical fairness assumption on either individual direction is needed.

### Five returns with a public preparation

For a shorter example use the gain-2 recurrent pair of PR 175, initial $b=0.88$ and echo delay 0.578. Eight public simultaneous launches 13 units apart, with the echo routes on and ordinary feedback off, reach this rate from 0.08. Each early echo adds 0.10, every late window remains protected and every new input arrives at rest. Now activate the ordinary links and count from a new simultaneous launch. For $n=0,1,2,\ldots$ the rates after the echoes are $0.98,1.08,1.10,\ldots$. The writing thresholds in units of time are

$$
1+\log(5/2)/b_n-0.578-1.25
=0.1069905\ldots,\ 0.0204173\ldots,\ 0.0049915\ldots,\ldots
$$

For the heights $(1,1,0,1,0)$ the only writes occur at returns 2 and 4. Every gap is 0 or 0.010. The earlier cell receives $w_*=0.0094751355\ldots$ in log gain on each write, the other zero. The two even rounds preserve the orientation convention. The first excursion is balanced. Swapping the pair of delays at rounds 1 and 3 flips its sign, retains every anonymous date and reverses the relation. After clearing the pending ordinary copies at rest, a common restart on the echo ports gives gap $L(2)-L(2e^{2w_*})=0.018758554\ldots$ for two writes on the same side and zero for split writes. No earlier synchronized finish can expose a relation between two writing excursions in this preparation. The first possible write is at 2. A return to zero after that write needs at least one step. A second writing excursion that returns to zero takes at least two more steps.

With independent fair directed signs the height pattern occurs on $8/4^5=1/128$ of draws. Its maximum probability under temporal exchangeability is $1/10$. Each compatible count vector has multiplicities $3,1,1,0$ in some order, and exactly two of its twenty permutations work. The universal fairness statement is conditional on seeing the pattern. It gives no positive lower bound on its frequency.

## 7. What survives a cooperative handoff?

Fix **one** realized history, including every random fluctuation and all four angles. Suppose the witness can give another operator the original cells in their positions, the interface, all transferable information and any continued assistance. Suppose the verifier observes only the equipment and its exchanges, with no separate physical input from the operator. Given the same question and state, the response and next state then have the same joint law in both situations. Condition on the verifier's own randomness and iterate this equality for each successive question. The complete decision distributions agree, also for an adaptive verifier with fresh physical randomness at each step. For a finite stopping time, sum over its possible values.

$$
\Pr(\text{accept after handoff}\mid\text{history})
=\Pr(\text{accept with original operator}\mid\text{history}).
$$

No independent second realization enters this equality. In particular it still holds if the first read consumes a different device as in [the one-use experiment](read-once.tex). Here the pair physically distinguishes two histories. Nothing in its response distinguishes two people holding the same pair. A proof of exclusive delivery to a person would need a measurable physical dependence on that person that survives the allowed cooperation. This construction establishes no such dependence.

## Reproduce

From this directory run

~~~sh
python3 -I -B random_contact.py --cell > actual-random-contact.txt
diff -u random-contact-results.txt actual-random-contact.txt
~~~

Python 3.10 or later suffices for the interval proofs and finite enumeration. Omit the option for that subset. With NumPy and SciPy installed, the option also runs the repository cell simulator. The continuous experiment uses the selected source's emission as input, centred offsets $U=-x/2,V=x/2$, both signs, five magnitudes, two waits and omission controls. Translating the second pair together inside the stated bounds preserves the calculation because both cells have already returned to rest. The discrete check enumerates every directed path through seven returns and tests the criterion by conditioning on each record and count vector. With the option enabled, all eight selected five-return paths also run through the nominal cell simulator. The simulations check the nominal model. They cannot establish a physical source of randomness.
