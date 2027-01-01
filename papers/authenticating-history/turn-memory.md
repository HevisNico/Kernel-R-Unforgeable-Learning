# How much of the first contact has to survive a replacement?

[Material law](shared-trace.md) · [Rank from R pulses](first-origin.md) · [Decoder and checks](turn_memory.py) · [Expected output](turn-memory-results.txt)

**Four well-spaced sites out of 128 suffice at each change.** Keep sites 0, 32, 64 and 96 while replacing the other 124. Next keep 16, 48, 80 and 112 while replacing the rest. No original site remains. Under the energy and continuity conditions below, the number of turns is still the one written at the first contact. The four retained positions can change at every step.

![Two successive replacements keep four different sites each time. The gap between retained sites determines what survives.](turn-memory.svg)

Three results follow for the proposed material model.

* The exact criterion for a set of fixed samples is that **every block of 33 consecutive sites contains a sample**. Three queries cannot always recover the turn, even if later queries depend on earlier answers.
* The same criterion gives a decoder for faulty measurements. With all 128 samples it handles 16 arbitrary errors per field. With four evenly spaced samples it tolerates Euclidean error 0.01 at each one.
* An alternative write uses the same four fields on each face to retain a public rank and all four signs for up to eight simultaneous meetings with a rigid square sensor. It needs no tracer bath or tracking between dates. It requires an oriented path during acquisition.

The exact thresholds apply to the class of all fields below the energy bound. Reachability from a particular R preparation could narrow that class. The four **positions read on one field** and the four **directions of the incident motion** are different quantities.

## 1. What is being preserved?

Each material field consists of 128 planar vectors $u_i$ in cyclic order, with energy

$$
E(u)=\sum_{i=0}^{127}\left(\frac12|u_{i+1}-u_i|^2+
\frac14(1-|u_i|^2)^2\right)<0.20 .
$$

Indices are modulo 128. The memory is the integer winding $m(u)$ of the polygon joining the vectors, in order, around zero. On the regular pattern $u_i=\exp(2\pi\mathrm i mi/128)$ it equals $m$ for $m=-1,0,1$.

The [previous derivation](shared-trace.md#3-what-keeps-a-turn-on-the-same-body) bounds the energy after writing by $10/64+0.04335<0.20$ for the proposed gradient dynamics driven by the recovery rates of R. It proves preservation across replacements of up to six consecutive sites. We keep that dynamics and its energy bound. We enlarge the permitted replacement sets. In particular, if each instantaneous change is non-increasing in energy and the sequence is locally finite, the same integrated estimate applies across the changes. The geometric result below needs only the energy bounds on the two states at each change.

### The sampling theorem

For a set $S$ of registered sites define

$$
d(S)=\min_{j=0,\ldots,127} |S\cap\{j,j+1,\ldots,j+32\}|.
$$

For two fields write $D_S(u,v)$ for the number of sites in $S$ with $|u_i-v_i|>0.002$. Then

$$
\boxed{\displaystyle
\min_{\substack{E(u),E(v)<0.20\\ m(u)\ne m(v)}}D_S(u,v)=d(S).}
$$

In particular, a different turn requires a **whole run of 33 sites** with changes greater than 0.002. If each run of 33 contains a site whose vector stays within 0.002 of its earlier value, the turn is preserved. For exact retention this allows up to 32 consecutive replacements in each gap, with any number of disjoint gaps. The number of replaced sites alone is insufficient to decide.

### Step 1. An energy cost for a change of angle

Use half of each endpoint potential on an edge. With $p=(|x|^2+|y|^2)/2$ for the endpoint vectors and $c=\cos\delta$ for their principal angle, the edge share is

$$
e=\tfrac12|x-y|^2+\tfrac18\big[(1-|x|^2)^2+(1-|y|^2)^2\big]
  \ge p(1-c)+\tfrac14(1-p)^2 .
$$

Indeed each site is nonzero by its potential, and $x\cdot y>0.30$ from the bound on one edge and **both** endpoint potentials in the previous note. Thus $c>0$, $|x||y|\le p$ applies with the right sign, and Jensen's inequality gives the potential term. If $c\le1/2$ the minimum over $p\ge0$ is $1/4$, impossible. Otherwise the minimum at $p=2c-1$ gives

$$
e\ge\psi(|\delta|),\qquad \psi(x)=\cos x(1-\cos x).
$$

Since $e<0.20$, we have $c>0.72$ and $|\delta|<0.8$. All angles here are in radians.

We also need a lower bound on the magnitude at a sample. For a site of magnitude $r$, add its potential, its two incident links and the two neighbouring potentials. A neighbour minimizes its contribution by aligning with the site and taking magnitude $r^{1/3}$. Thus

$$
 E\ge F(r)=\tfrac14(1-r^2)^2+
 2\big(\tfrac12 r^2+\tfrac14-\tfrac34 r^{4/3}\big).
$$

On $[0,1]$, $F'(r)=r^3+r-2r^{1/3}\le0$ and $F(0.60)>0.20$. Every site therefore has magnitude greater than 0.60.

### Step 2. A short arc cannot conceal a half-turn

Let the **signed** sum of the principal edge angles on an arc of $r$ edges be $P$. The complementary sum is $2\pi m-P$. Write $U,V$ for the sums of absolute edge angles on those arcs. If $|P|\ge\pi-\Delta$, then

$$
U\ge\pi-\Delta,\qquad U+V\ge2(\pi-\Delta).
$$

For $m=0$ the two signed sums cancel, and for $m\ne0$ the total variation is at least $2\pi$. Using just the absolute variation of the first arc as a premise would miss the possibility of backtracking.

For $g=32$ or 33, put $\theta=\pi/g$, $\phi=\pi/(128-g)$ and $a=\psi'(\theta)>b=\psi'(\phi)>0$. Both tangents support $\psi$ on the whole interval $[0,0.8]$. To verify this, on $[0,0.5]$ the second derivative $4\cos^2x-\cos x-2$ is positive. Beyond 0.5, $\psi$ increases up to 0.8 and exceeds 0.10, whereas each tangent is at most $\theta x<0.08$.

For $r\le g$ use the tangent at $\theta$ on the arc and the tangent at $\phi$ on its complement. With $A(x)=x\psi'(x)-\psi(x)$ increasing between $\phi$ and $\theta$, this gives

$$
\begin{aligned}
E &\ge aU+bV-rA(\theta)-(128-r)A(\phi)\\
  &\ge (a+b)(\pi-\Delta)-gA(\theta)-(128-g)A(\phi)\\
  &= g\psi(\theta)+(128-g)\psi(\phi)-(a+b)\Delta .
\end{aligned}
$$

Here $aU+bV=(a-b)U+b(U+V)$. For these small angles $\psi(x)\ge x^2/2-7x^4/24$ by writing $\psi=z-z^2$ with $z=1-\cos x$, and $\psi'(x)\le x$. Consequently the lower bound is at least

$$
\sum_{k\in\{g,128-g\}}
\left(\frac{3.14159^2}{2k}-\frac{7(22/7)^4}{24k^3}
-\frac{(22/7)\Delta}{k}\right).
$$

| Maximum gap $g$ in edges | $\Delta$ | Energy bound for the excluded angle | Permitted error per measured vector |
| --- | --- | --- | --- |
| 33 | 0.004 | Above 0.20014 | 0.001 |
| 32 | 0.034 | Above 0.20026 | 0.010 |

Both bounds contradict $E<0.20$. Thus $|P|<\pi-\Delta$. The table's error $\varepsilon$ satisfies $\varepsilon<0.60\sin(\Delta/2)$, so each endpoint direction changes by less than $\Delta/2$. This follows by drawing the tangent from the origin to the disk of possible measurements.

### Step 3. Recover the turn and prove the exact threshold

Read sites in cyclic order with gaps at most $g$. Take the principal angle between each consecutive pair of measured vectors, including the last and first. By Step 2 each such angle equals the true signed sum on that arc plus the difference of the two measurement angle errors. Those errors telescope. Dividing the sum by $2\pi$ gives the true integer exactly. One may equivalently count oriented ray crossings of the measured polygon, as in the script.

If sites with $|u_i-v_i|\le0.002$ met every block of 33 sites, their midpoints would be a common set of measurements accurate to 0.001 for both fields. The decoder would give the same turn. Hence fields with different turns differ by more than 0.002 on an entire block of 33. At least $d(S)$ of those sites belong to $S$.

For equality choose a block attaining $d(S)$ and use it as the **interior** of an arc of 34 edges. On unit vectors advance by $+\pi/34$ per edge in one field and $-\pi/34$ in the other. The endpoints agree. On the remaining 94 edges use $+\pi/94$ in both. The turns are 1 and 0, and both energies equal

$$
34(1-\cos(\pi/34))+94(1-\cos(\pi/94))
\le\frac{\pi^2}{2}\left(\frac1{34}+\frac1{94}\right)<0.198 .
$$

The interior differences have size at least $2\sin(\pi/34)>0.002$. This proves equality in the theorem. It also shows why the 32-site limit on a contiguous replacement is sharp for the energy class, even with no increase of energy.

**Four samples are necessary even with adaptive choice and exact measurements.** Rotate the site numbering so the first queried site is 0 and answer with phase 0. Let the second query be $y$.

* If $34\le y\le94$, answer with phase $\pi$. The two arcs between 0 and $y$ have lengths at least 34. Start with a uniform positive half-turn on each. After the third query, reverse the half-turn on an arc with no query in its interior. Nothing observed changes. The turns are 1 and 0, with both energies bounded by the same upper estimate as above since $1/k+1/(128-k)$ is largest at the endpoints of $[34,94]$.
* Otherwise use slope $+\pi/94$ along the short arc in the positive cyclic orientation. This fixes the second answer. The other arc has at least 95 edges and, even after the third query, contains 34 consecutive edges with no query in their interior. Place the two alternatives of the equality example there. This includes repeated queries, taking the short arc to be empty if $y=0$.

Thus even the third answer can agree. Four equally spaced sites suffice. Their four principal increments have sum strictly between $-4\pi$ and $4\pi$. In particular **the only possible turns are $-1,0,1$**, and the three regular patterns realize them.

## 2. Renewal with no permanent site

A material change can be discontinuous. It need only respect the energy rule and preserve enough overlapping measurements at that change. Four exact survivors at quarter-turn positions suffice. They can even drift by 0.02 in vector norm when the before and after fields both obey the bound, by applying the midpoint argument with $g=32$ and error 0.01.

A refill rule requiring no copy of discarded sites is to minimize the energy over the new vectors with the survivors fixed. The polynomial is coercive in the missing vectors and has a minimum. The previous field is feasible, so this cannot increase energy. Every minimizing choice preserves the same turn. This is an existence argument for repair. It does not assert that a real material finds a global minimum.

Here is an explicit example without optimization. Start with a regular field of turn $+1$ or $-1$ and radius 1. Read the turn and initial direction from the four surviving sites. Use the fitted regular directions at radius $r=0.999$ for the other 124 sites. On the second change keep the four offset sites from the opening example and refill all others at that radius, using only these four directions. For $w=1-\cos(2\pi/128)$ the three energies are

$$
\begin{aligned}
E_0&=128w,\\
E_1&=(120r^2+8r)w+4(1-r)^2+31(1-r^2)^2,\\
E_2&=128r^2w+32(1-r^2)^2 .
\end{aligned}
$$

There are eight edges with different endpoint radii at the intermediate stage. Substitution gives $E_2<E_1<E_0$, checked with rational bounds. For turn zero, refill with the common unit vector. Two consecutive changes replace every original storage site. The cyclic order and the physical correspondence of the surviving sites at each step remain essential. The theorem preserves the turn. It allows individual vectors and the detailed history of replacements to be lost.

## 3. Reading through arbitrary faulty reports

Now fix the sample layout $S$ before reading. At most $b$ reports have arbitrary values at unknown positions, at most $e$ further reports are missing at known positions, and all other reports have vector error at most 0.001. The measurements refer to one simultaneous field in known cyclic order.

**Exact condition.** A decoder that always recovers the turn exists precisely when

$$
\boxed{d(S)\ge 2b+e+1.}
$$

If the condition fails, use the two fields from Step 3 in a least-sampled block. Erase up to $e$ disagreements and split the remaining disagreements into two groups of size at most $b$. On one group return the first field's values and on the other return the second's. The same record is allowed for both fields. This is the usual [distance argument for correcting errors](https://zoo.cs.yale.edu/classes/cs323/doc/Hamming.pdf), applied to distinguish different winding classes.

**A constructive decoder.** Discard the flagged erasures and put $q=2b+1$. Every 33-site block still contains at least $q$ reports. Try each remaining report as a starting point.

1. List all other reports in positive cyclic order after this start. Put the first into path 1, the second into path 2 and so on, cycling through $q$ paths. Add the common starting point at both ends of each path.
2. Take one winding vote per path. Use a strict majority of all $q$ votes for this start. A zero vector or an edge through zero gives an abstention, still counted in the denominator.
3. Return a strict majority over all starting points. Refuse on insufficient coverage or no majority.

Each interior jump goes to the $q$-th next report. The initial and final jumps span at most $q$ successors. All gaps are at most 33 edges because every block of 33 contains at least $q$ reports. For a reliable start, the path interiors are disjoint, so at most $b$ paths contain a faulty report. Every other path reads the correct turn by Step 3. Finally more than half of the starts are reliable. The decoder takes quadratic time in the number of reports once coverage has been checked.

**Minimum fixed layout.** Double counting 128 blocks, with each selected site counted 33 times, gives $|S|\ge\lceil128(2b+e+1)/33\rceil$. For $2b+e+1\le33$ let $M$ equal this lower bound. Select $i$ exactly when

$$
\left\lfloor(i+1)M/128\right\rfloor-\left\lfloor iM/128\right\rfloor=1.
$$

The differences are periodic and each block of 33 telescopes to at least $\lfloor33M/128\rfloor$. This attains the bound. Larger fault budgets are impossible even with all 128 reports.

| Arbitrary errors | Flagged erasures | Minimum sites per field |
| --- | --- | --- |
| 0 | 0 | 4 |
| 1 | 0 | 12 |
| 1 | 2 | 20 |
| 4 | 0 | 35 |
| 8 | 0 | 66 |
| 16 | 0 | 128 |

The exact fixed-layout count makes no claim about the minimum number of adaptive queries in the faulty case.

## 4. Using the four fields without a tracer bath

The [earlier construction](shared-trace.md#4-which-two-bodies-actually-met) gives each field one incident sign. Identical words then leave identical winding vectors on different pairs. The surrounding tracer supplies the missing relation. Here we change the write so that the four turns jointly retain **which contact** as well as **which four signs**.

### Why some additional information is necessary

Fix a batch of $n$ equal words and a fixed public context. Suppose the only observations that depend on the presented faces are two local signatures $x_i,y_j$. Even if the verifier can request any available device, define $D(x_i,y_j)$ to mean that some admissible presentation is accepted. Requiring $D(x_i,y_j)$ exactly for $i=j$ forces both lists to be injective. For example $x_i=x_h$ would give the same answer against $y_i$ for both objects.

Thus removing the bath while retaining only two local observations has a price. The individual records must distinguish the encounters within the batch. We obtain this distinction from the public geometry of acquisition. It carries no secrecy. A rank can recur in the next batch.

### Capacity and encoding

Let $d$ be the number of possible words and let $L$ number them from 0 to $d-1$. Require the turn vector on one face to recover the full pair $(k,w)$ of rank and word, or to indicate no contact. A field has exactly three possible turns. Four fields have 81 vectors. Reserving zero for an untouched face gives the exact capacity

$$
dn+1\le 3^4,\qquad n\le\lfloor80/d\rfloor.
$$

This assumes that each rank can see every word in the chosen alphabet. With $r$ fields the corresponding count is $dn+1\le3^r$. The bound concerns a decoder of winding numbers alone. It does not bound the information in the full microscopic state.

**Eight meetings for the actual square.** In the [rigid square experiment](circulation.md#2-four-views-of-a-single-motion) fix the oriented axes and set $P_j=u_j\cdot u_{j+1}$ for the four incident velocities. Opposite products obey $P_j+P_{j+2}=2|U|^2$. Nonzero products leave exactly three possibilities per opposite pair. Number $(+,+),(-,+),(+,-)$ by $0,1,2$ respectively, with index function $t$. All nine combinations occur. In units with $a=1$, the motions $(U,\omega)=((3,1),1),((3,1),3),((3,0),4)$ and their quarter turns give every case. Common positive rescaling leaves signs unchanged. Thus take

$$
L(w)=t(s_0,s_2)+3t(s_1,s_3),\qquad d=9 .
$$

For $0\le k<n$ write $J=1+dk+L(w)$ in four ternary digits, least significant first. Map digits $0,1,2$ to turns $0,+1,-1$. Store this vector on the object and its negative on the witness. Decode the witness after negating its vector. Reject zero and numbers above $dn$. This is a joint encoding. A particular field no longer has the meaning of a particular incident sign. It fits eight ranks for the square. A ninth would require 82 states counting the blank. For unrestricted four-bit inputs set $d=16$ and take $L(w)$ to be the binary value, first bit most significant. Five ranks then fill the memory exactly.

**What if only the R rows need to retain the signs?** The same write table with $J=1+k$ for every word distinguishes 80 ranks. Keep the four-view gate and the live row comparison below. The surface now reveals only the rank. Even with all words equal, the injectivity argument above requires at least one distinct nonblank vector per rank on each face. This version reaches that bound at the cost of losing the independent surface reading of the signs.

### How R selects the write

Use one closed batch of $n$ occupied stations within the chosen capacity, with an indivisible object–witness contact at each. Use the physical four-view motion and the surface guards of [shared-trace, Section 1](shared-trace.md#1-what-is-given-to-the-verifier). Use the [open path and ranked reciprocal rows](first-origin.md#2-a-rank-computed-by-r-during-the-first-episode) across the objects. Orient the path consistently, keep the same contacts through all required deliveries and exclude other preparation inputs. All stations have the same wiring. In particular no cell is initialized with its rank.

At $0^+$ the central sensor derivatives select the incident sign rails. Waves on the open path then identify a rank. In view $j$, the gate $(k,s)$ needs a pulse from $k$ steps on the left, one from $n-1-k$ steps on the right, and the local sign $s$. At position $i$ both distances can exist only if $k\le i$ and $n-1-k\le n-1-i$, hence $k=i$. With all signals present the ranked pulse arrives as a FIRE in $S+(0.666,0.670)$, where $S=2n$. The first signs are present at the trigger. Completion of the rank takes positive time.

For all three capacities use the path delays from the linked construction with basic delay in $[1.33343,1.33346]$. The simultaneous triple fires at age $0.666573<f<0.666574$. Each hop, including the basic part of the final alignment, then takes between 2 and $2+0.000034$. Even at $n=80$ the accumulated spread is below 0.003. The longer path requires contact through the later write time below.

Use additional copies of those gate outputs on the object side. The ordinary reciprocal preparation continues unchanged. For each rank use the following gates.

* Use four pattern gates for views 0 and 1, and four for views 2 and 3. For each ordered bit pair route the first matching rail to both outer ports and the second to the centre.
* Use sixteen word gates to combine the two pair results for that same rank by the same rule.

These are $24n$ fresh R cells per station. Use delay 1 per connection. With the [birth gains and interval bounds](first-origin.md#2-a-rank-computed-by-r-during-the-first-episode), two or fewer ports have excess at most $1.5h(1)<0.9$. Three near-simultaneous ports fire between 0.666 after the earliest and 0.667 after the latest. The arrival spread stays below 0.006. Thus only the actual $(k,w)$ emits, in $S+(3.998,4.004)$.

When using the nine-word alphabet, leave the seven physically excluded words disconnected from the writers. Fan the selected valid output to four fresh writers through delay 1. The wiring is a fixed table with one destination port per digit. A gives $+1$, B gives $-1$ and C gives 0. Even the zero digit causes an actual write. A single central pulse has excess at most $1.2h(1)<0.670$ and the final central gain is $1.2e^{0.6}<2.187$, below the permitted cap. An outer pulse is smaller. Each therefore receives a full exposed ERROR and the selected log-gain increases by 0.6.

In each writer use the [material write of Section 2](shared-trace.md#2-one-native-write-drives-both-memories) with the following changes. The stop variable is the sum of the **three** log-gain increases from birth. The three actuator directions use $\sigma=+1,-1,0$ for A, B, C respectively. For zero the actuator factor $\exp(\pm2\pi\mathrm i\sigma l/128)-1$ vanishes. The motion of the C gain closes the same gate as the other two. Thus the turns become the stated integers on the two coupled faces and no later native gain motion can repeat the write.

Keep the surfaces coupled through $S+6.259$. As a uniform completion step give all four writers C at $S+16$ with outgoing emissions isolated. This is redundant on completed writes. If a writer received nothing, the central pulse closes it at zero by $S+17.255$. A missing word is not a successful enrolment. Include the extra cells in the closed population used in the material energy estimate. Preserve the reciprocal circuit's original protected schedule through $S+162$.

### What follows on return?

Require the two actual faces to decode to the same valid $(k,w)$ and require the **same physical row address** $(k,w)$ to pass the [live reciprocal test](paired-read.md#3-a-reciprocal-test-with-no-readout-of-internal-state). In the rank-only version compare $k$ to the faces and require the live rows to agree on both $k$ and $w$. Only the word of the original contact at rank $k$ has two eligible rows. Retain the reciprocal test's direct port monitoring, complete mandatory deliveries, closed population and prohibition of resets, settings writes, substitutes and port permutations. The devices themselves can change hands. For local delivery require the same simultaneous face observation and guarded actuator as in [shared-trace, Section 5](shared-trace.md#5-the-decision-including-delivery).

A clean complete contact produces the two required turn vectors and two eligible rows. Later replacements of the kind proved above preserve the vectors. A successful reading requires a recovery rate below 0.199 on both physical rows. Every other station's row of that address is capped at 1.10. Only the two rows of this actual contact can qualify in the batch. The return increases each of their recovery rates by 0.30. Consequently a distinct second accepted firing pair cannot serve that address. Triggering at most one local action from the same two physical emissions remains a condition of the actuator.

This removes the repeated-word ambiguity and the need for the tracer under the new acquisition assumptions. It leaves no rule for mixing batches that reuse ranks. It also leaves [the human control question](beneficiary.md) unchanged. A cooperating witness can follow someone else's instructions while all surface, device and delivery observations remain identical. Exclusive knowledge of a copyable result is a [separate issue](receipt.md).

## 5. Reproduction

~~~sh
python3 -I -B turn_memory.py > actual-turn-memory.txt
diff -u turn-memory-results.txt actual-turn-memory.txt
python3 -I -B shared_trace.py > actual-shared-trace.txt
diff -u shared-trace-results.txt actual-shared-trace.txt
python3 -I -B first_origin.py > actual-first-origin.txt
diff -u first-origin-results.txt actual-first-origin.txt
~~~

Python 3.10+ and the local standard-library scripts suffice. The checks use rational bounds, exact phase fractions for the adaptive query examples and integer predicates in the decoder. The renewal and noisy sample fixtures use floating-point trigonometry before rounding. The examples complement the proofs above. They do not validate a physical material or provide a Lean proof.

The principal-angle reconstruction is a form of [phase unwrapping, Itoh (1982)](https://doi.org/10.1364/AO.21.002470). The derivation here supplies the gap bounds for this particular discrete energy. The fault count uses [Hamming's distance principle (1950)](https://zoo.cs.yale.edu/classes/cs323/doc/Hamming.pdf). No priority claim is made for those methods.
