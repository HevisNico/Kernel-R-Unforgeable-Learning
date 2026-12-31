# Can the first contact leave a relation that survives a handoff?

[First motion](witness-path.md) · [Native write bounds](circulation.md) · [Reciprocal reading](first-origin.md) · [Checks](shared_trace.py) · [Expected output](shared-trace-results.txt)

Two objects meet two witnesses. Both meetings give exactly the same four signs. Everyone exchanges equipment and the witnesses trade places out of sight. Which witness met which object?

**Conditional result.** A proposed material model answers this question without observing the intervening motion. It combines two different pieces of evidence.

* On the object and on the witness, the four first signals drive opposite turns of a material field. The turns survive even if every site is gradually replaced under an explicit local energy rule. They record participation and the four signs.
* In the surrounding plane the same signals complete a closed trace. It winds zero times around every individual body. The order of its passages around two bodies recovers the actual pairing, even when every sign agrees in the two meetings.

Only the input directions, plasticity and readout use the existing R cell laws. The surfaces, tracer, coupling and measurement rules below are additional physical hypotheses. No experiment on people is claimed. Section 6 explains why even perfect recognition of this material relation does not prove exclusive human control.

![The ordered trace has four passes, two around each face. Both simple windings cancel. The score for the two faces together is one.](shared-trace.svg)

## 1. What is given to the verifier?

Consider a finite population of material objects and witness bodies, modelled as closed circular faces of radius 5. All are initially unmarked. Their interiors stay pairwise disjoint throughout. Bodies retain their cyclic organization and orientation. Their roles are visible, their individual names are hidden. Each participates in at most one meeting in a single batch. Each occupied station contains one object and one witness. There can also be bodies that never participate. Names such as $O_i,W_r$ are used to state correctness only.

At the first trigger, a station takes the four velocities at $c+a e_j$ on the witness face, with the four unit directions $e_j$ in cyclic order. Require $\|c-W_r(0)\|+a<5$ where $W_r(0)$ denotes the centre. All four sites must physically couple to that face. The other end of the contact is the object surface in the same station. As in the [first motion experiment](witness-path.md#first-contact-at-0), a rigid face gives

$$
u_j=U+\omega a J e_j,\qquad s_j=\operatorname{sgn}(u_j\cdot u_{j+1}).
$$

Here $U$ is the velocity at $c$, $J$ is a quarter turn and all four dot products must be nonzero with sign errors excluded. The initial trigger and routing are protected. The same two faces stay coupled to the station throughout the write, through time 1.255. This is a finite contact duration. Switching the surface before writing finishes would invalidate the link to the trigger.

The writer starts at the same time as the single-head test preparation, which completes at time 162. After preparation the participants may hand over **all R hardware**, copy every classical record, coordinate their motions, stir the medium and apply the inputs specified below. Between preparation and return there is no tracking. The construction uses no secret word or persistent serial number. Each allowed replacement acts on at most six consecutive sites per field and does not increase that field's energy. The verifier retains independent access to the actual surfaces, trace and local actuator. The readings at return are a simultaneous observation of the actual faces and, when present, the tracer. A photograph supplied by an operator cannot replace that measurement.

The target statement is about the two physical faces presented together at return. A clean true pair should pass and every accepted pair should have participated together. Presenting an entirely different true pair changes the question. No name or civil identity is recovered.

## 2. One native write drives both memories

In parallel with the [single-head reciprocal experiment](first-origin.md#4-writing-and-consuming-the-relation) use four additional R cells, one per view. Give the same first sign pulse to outer port A for $+$ or B for $-$, with the centre silent. Use the [reference cell laws](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md), nominal thresholds, exact rest, initial outer gains 0.3, initial recovery 0.08, energy 100 and independent fixed per-port parameter variations of up to 0.3%. No other write inputs are present during acquisition.

The active auxiliary has right derivative $M_{j,s_j}\ln4$ at $0^+$ and the other outer derivative is zero. The [single-pulse estimates](circulation.md#3-a-write-window-that-cannot-reopen-under-native-inputs) give excess below 0.168, no FIRE and one full exposed ERROR. The selected log-gain increases by $8(0.1-0.025)=0.6$ before time 1.255. Define

$$
S_j=z_{j,+}+z_{j,-}-2\ln(0.3),\qquad
h_{j,\sigma}(t)=\frac{\dot z_{j,\sigma}(t)}{0.6}
                  \mathbf 1\{S_j(t)<0.6\}.
$$

Each actuator is driven by actual gain motion. The integrated drive is one for $\sigma=s_j$ and zero otherwise. The gate cannot reopen because both log-gains are nondecreasing. This applies to every writer in a closed batch after each has completed its protected write. Exclude fresh writers, settings writes, resets and independent injection into the write ports of the material. The cell dynamics alone cannot impose these laboratory conditions.

**What happens when?** The first sign exists in the initial sensor direction. The permanent material changes arise later during ERROR. No discontinuity of charge, winding or memory is postulated at time zero.

### Writing opposite turns

Each face has four fields, each consisting of 128 planar vectors at cyclically adjacent material sites. Identify a vector with a complex number and use a common orientation. Each field starts at $u_l=1$. During the write an ideal transducer imposes, for each view $j$ and site $l=0,\ldots,127$,

$$
\dot u_l^{\,\pm}
 =\sum_{\sigma=\pm1} h_{j,\sigma}(t)
      \bigl(\exp(\pm 2\pi i\sigma l/128)-1\bigr).
$$

The upper sign acts on the object, the lower on its witness. These coordinates refer to the material surface, independently of any later rotation. The drive is off on every uninvolved face.

At progress $H=\int_0^t h_{j,s_j}(r)\,dr$, the field is exactly $1-H+H\exp(\pm2\pi i s_j l/128)$. Its polygon passes through zero at $H=1/2$ at site 64. At completion its winding about zero is $s_j$ on the object and $-s_j$ on the witness. An unexposed field has winding zero. The permitted crossing of zero during preparation is essential.

## 3. What keeps a turn on the same body?

The following finite material law is a design assumption. It gives a quantitative reason why a later turn cannot be created or moved by allowed operations. Define the energy of one cyclic field by

$$
E(u)=\sum_{l=0}^{127}\left(
\frac12|u_{l+1}-u_l|^2+\frac14(1-|u_l|^2)^2\right).
$$

After writing, let $\dot u=-\nabla E+f$ in the real vector coordinates. For a closed fleet of $N$ R cells the allowed external force on each field is

$$
 f(t)=\frac1N\sum_{i=1}^{N} g_i(t)\,\dot b_i(t),
 \qquad \|g_i(t)\|_2\le0.1.
$$

Here $b_i$ is the recovery rate of cell $i$ and the norm covers the whole 128-site field. The profiles may vary with time and observations, including zero when unplugged. This permits moving the cells, changing their connections to the material and choosing additional admissible pulse times. Only the indicated mechanical coupling supplies external work to these fields. The bound is on the transducer, with no total duration or pulse-count budget.

**Energy bound.** Each field starts its free evolution with energy at most $256\sin^2(\pi/128)<10/64$. The native MARK law and cap give

$$
0\le\dot b_i\le\tfrac32(1.003)\,50\ln(5/4)<17,\qquad
\int\dot b_i\le1.1-0.08=1.02.
$$

By convexity of the squared norm,

$$
\int\|f\|^2\le \frac{0.01}{N}\sum_i\int\dot b_i^2
  \le 0.01(17)(1.02).
$$

Completing a square gives $\dot E=-\|\nabla E\|^2+\nabla E\cdot f\le\|f\|^2/4$. Thus at every later time

$$
E<10/64+0.04335=0.19960<0.20 .
$$

This also holds across any locally finite sequence of instantaneous replacements that never increase the affected field's energy. The potential confines each coordinate. The estimate applies to absolutely continuous evolution between operations.

**No crossing.** At every site $|u_l|^2>0.10$ by the potential term. At adjacent sites $x,y$,

$$
 E\ \ge\ \tfrac12|x-y|^2+\tfrac14[(1-|x|^2)^2+(1-|y|^2)^2]
 =\tfrac12-x\cdot y+\tfrac14(|x|^4+|y|^4).
$$

Consequently $x\cdot y>0.30$. Expanding $|(1-t)x+ty|^2$ shows it exceeds 0.10 on the entire edge. No continuous allowed evolution can change the winding. If every measured vertex has Euclidean error at most 0.30, its polygon stays within 0.30 of the true polygon pointwise. Straight interpolation avoids zero and the winding readout is exact.

**Local replacement.** Even an instantaneous replacement of up to six consecutive sites preserves the winding if it leaves the other sites fixed and does not increase energy. To see this, write $\delta$ for the principal angular change on an edge. Then $|\delta|<\pi/2$ and

$$
 |x-y|^2\ge 2(x\cdot y)(\sec\delta-1)\ge (x\cdot y)\delta^2.
$$

The second inequality follows by integrating $(\sec t)''\ge1$ from zero. Summing gives $\sum\delta^2<0.40/0.30$. By Cauchy–Schwarz the total absolute angular variation over any seven edges is less than $\sqrt{7(0.40/0.30)}<\pi$. Before and after a replacement the same two retained endpoints determine the same signed angular increment in $(-\pi,\pi)$. All other edges agree. The winding therefore agrees as well.

Every original field site can be replaced in succession. For a concrete rule, with neighbours $x,y$ install a new vector $z$ minimizing the two incident edge terms and its own potential. The stationarity equation is $(1+|z|^2)z=x+y$. The Hessian $(1+|z|^2)I+2zz^\top$ is positive definite, so this local rule needs no knowledge of the winding. Apply it once at every site. This replaces all 128 storage elements, while the cyclic organization remains. It does not justify removing a whole face at once or relocating an intact ring to a different body.

**Limit of this first memory.** For a single occupied station, one object and only one witness face have the required opposite nonzero turns. No bath is needed in that case. Two pairs with identical sign words would have exactly the same individual winding vectors. Comparing only the two vectors would also accept the crossed pair. The next construction resolves that ambiguity.

## 4. Which two bodies actually met?

For more than one occupied station add an initially blank, ideal planar tracer medium. Each station uses the same public stencil around its two sites. The stencil does not depend on the names of the occupants. The two faces stay in their respective slots through the write. At writing, each stationary template and its two faces lie in a simply connected open region containing no other face. These regions are disjoint. They may be horizontal strips.

### Four arcs from the same first signals

In local coordinates the nominal object and witness centres are $(-20,0),(20,0)$. Join the points below in order and return to the start. Each row gives the start and three further vertices of one arc. Its last segment leads to the start of the next row, cyclically.

| View | Start | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| 0 | $(-10,-9)$ | $(-10,10)$ | $(-30,10)$ | $(-30,-9)$ |
| 1 | $(30,-7)$ | $(30,11)$ | $(10,11)$ | $(10,-7)$ |
| 2 | $(-32,-13)$ | $(-32,13)$ | $(-8,13)$ | $(-8,-11)$ |
| 3 | $(8,-13)$ | $(8,14)$ | $(32,14)$ | $(32,-12)$ |

The minimum distance to either nominal centre is at least 7. A centre may move by at most 1 from its nominal location during writing while retaining clearance from this stencil. The bounds allow small movements without changing the order of the four crossings up to homotopy.

During the protected write hold the medium still on the stencil. Let $\mu_j$ be unit line mass on arc $j$. For channel $(j,\sigma)$ deposit tracer at rate $h_{j,\sigma}(t)\mu_j$ using the same drive as in Section 2. At completion each arc is present in exactly its incident sign channel. The four arcs form one ordered closed curve, denoted $\Gamma$. No whole closed curve is preloaded. This is a spatially distributed actuator. Pure transport of a blank medium could not create the curve.

### Permitted motion without surveillance

After writing, carry all tracer points and all face centres by the same planar flow $\dot x=V(x,t)$, rigid on each disk. Assume a complete flow, continuously differentiable in space, with the spatial Lipschitz bound locally integrable in time. No diffusion, new deposition, removal, cutting or independent motion across the material is included. The velocity may otherwise be chosen cooperatively. For any two points the distance under the flow is bounded below by the initial distance times $\exp(-\int \operatorname{Lip}_x V\,dt)$, by the differential inequality for distance. Thus no tracer point can cross a face centre, distinct material points remain distinct and the closed curves persist. A given curve may already have transverse self-intersections. The invertible derivative preserves their transverse branches.

These laws supply the continuity. The verifier observes no position, curve or path between the end of the write and the return. The measurement at return must recover the ordered curves, up to cyclic start and reversal. It must follow the correct branch at each crossing, for instance by tangent continuation at isolated transverse double points. The stencil has nine such crossings and no vertex on another segment. A set of unordered image pixels alone is insufficient.

### A score that uses both centres

For a presented pair of distinct centres $o,w$ identify the plane with the complex numbers and normalize each curve to

$$
 \gamma(u)=\frac{\Gamma(u)-o}{w-o}.
$$

The two centres now lie at 0 and 1. Draw parallel upward cuts from them. For a transverse crossing of the first cut record $a$ going left and $a^{-1}$ going right. Use $b,b^{-1}$ for the second cut. Other centres play no role. Use a generic, arbitrarily small perturbation of the polygon or the cuts to avoid degeneracies.

Maintain two running sums $x,y$, initially zero, of the signed $a$ and $b$ crossings. For every $b^\sigma$ add $\sigma x$ to an accumulator $A$ **before** proceeding. Require $x=y=0$ at the end. Reject malformed or incomplete readings.

| Crossing | $x$ after | $y$ after | $A$ after |
| --- | --- | --- | --- |
| $a$ | 1 | 0 | 0 |
| $b$ | 1 | 1 | 1 |
| $a^{-1}$ | 0 | 1 | 1 |
| $b^{-1}$ | 0 | 0 | 1 |

The two winding numbers are zero. The joint score is one. Equivalently $A$ is the signed area of the closed lattice walk of running sums.

**Invariance proof.** As both centres and the curve move, the same normalization at each time gives a continuous deformation of a closed curve avoiding 0 and 1. For a polygon in general position a deformation changes the cut word by adjacent inverse insertions or deletions and cyclic changes of start. One way to see this is to approximate the deformation on its compact parameter cylinder by a generic piecewise linear one. The distance from the two punctures has a positive minimum. The approximation can stay within half that distance. Preimages of the two disjoint cuts have no endpoints at a puncture and cannot cross each other. Passing a turn of a preimage creates or deletes two consecutive opposite crossings. Moving the start past a crossing cycles the word.

Inverse neighbours cancel in the sums and in $A$. The final sums are invariant. When they vanish, changing the cyclic start translates a closed lattice walk and preserves its area, since the total vertical increment is zero. Reversal negates the area. Thus $|A|$ is invariant even with no orientation mark on the trace. All single-centre windings start at zero and stay zero.

**Pair theorem.** Sum $|A|$ over all the measured closed curves for the candidate centres $o,w$. The sum equals 1 exactly when those two faces met at the first event and 0 otherwise.

At writing, a station's own two centres give the word in the table. The allowed centre offsets preserve that result by the clearance bound. For a pair containing one or neither of those centres, any selected centre foreign to the station is outside its simply connected region. The curve contracts within the region if no selected centre is present. With one present, its winding there is zero, so it also contracts in the once-punctured region. The contribution for that candidate is zero. Apply invariance separately to every curve and every material pair. This proves the theorem, including simultaneous encounters with identical signs and arbitrarily interchanged final locations.

**Finite readout.** In an ordered sampling with arclength gap at most $\ell$, polygonal interpolation differs from the true curve by at most $\eta+\ell/2$ when sample position error is at most $\eta$. At fraction $t$ of one arc the chord error is at most $2t(1-t)\ell$ by the triangle inequality. If centre errors are at most $\varepsilon$, the conditions

$$
 \eta+\ell/2+\varepsilon<5,\qquad 2\varepsilon<10
$$

ensure simultaneous straight interpolation of the curve and centres stays collision-free. The same score is therefore obtained. This assumes correct branch order and channel detection. The required number of samples can grow with the amount of stirring.

## 5. The decision, including delivery

For a single occupied station, use the two field readings of Section 3. In a multiple-station batch also require the score of Section 4. The verifier checks the following conditions together.

1. The live [reciprocal R test](paired-read.md#3-a-reciprocal-test-with-no-readout-of-internal-state) succeeds on a homologous row for a word $s$.
2. The actual object and witness faces have winding vectors $s$ and $-s$, respectively.
3. When using the bath, exactly one curve contributes 1 for the presented pair, its four sign channels agree with $s$, and the other curves contribute zero.
4. The effect is physically confined to the measured witness. For example, with centre error $\varepsilon$, aiming error $\delta$, effect radius $r$ and centre travel at most $L$ through completion, require $\varepsilon+\delta+r+L<5$ and unobstructed direct delivery. The local service is this effect alone.

With a clean first test on the corresponding devices and the specified measurement conditions, the actual pair passes. Conversely the field bound excludes the wrong word and all unexposed faces. For repeated words the pair theorem excludes the other witnesses. The last inequality keeps the whole effect inside the designated face until completion. This proves local attribution for any later input and motion within the model.

**What is consumed?** The R proof spends the particular accepted physical rows. The turns and curve are persistent. In a batch, another valid set of electronics for the same word could also be presented. The relation test alone provides neither a binding to a particular detached device nor a one-use counter per face. For one test per station with multiple devices, a separate binding of those devices to the station would be required.

### Check the exchange

Use two copies of the stencil centred at $(0,-20)$ and $(0,20)$ with identical signs. Keep the two object centres fixed. Rotate by $\pi$ inside radius 25 about $(20,0)$ and leave the exterior of radius 35 fixed. Between radii 25 and 35 use the angle $\pi(1-3q^2+2q^3)$ with $q=(r-25)/10$. Scaling the angle continuously from zero implements the motion. It carries the two witness disks rigidly to one another's places. The map has derivative norm at most $1+35(3/20)\pi<18$. Original arclength steps at most 0.2 therefore give final steps at most 3.6.

Ordering both sides by current height, the measured score matrix changes from the identity to the transposition. The material pairing stays fixed. The [script](shared_trace.py) calculates the crossings directly from the final polygonal samples without passing a list of trajectories to the scoring function. It then tests all 16,384 combinations of two abstract four-sign words, two candidate indices per side and a reported word. Comparing only the fields would retain 32 false matches. The trace excludes all 32 while retaining all 512 true matches. The enumeration includes all binary words even if a given mechanical transducer can only realize a subset.

## 6. What the witness can still delegate

The added physics distinguishes the **material pair**. Consider the same successful run with the same unique first experience, material fields, later motions, sign word, port currents, trace and local effect. In one history the original witness decides to request the action. In another a second person gives the order and the original witness cooperates in carrying it out. If these histories are both allowed, every observation in this proposal is identical. With the same verifier randomness, equality of the observations gives identical decisions even under adaptive questioning. A rule required to accept the first controller and reject the second cannot satisfy both obligations.

This argument does not require the experience or its physical trace to be copied. It keeps both intact and varies only who directs the operation. Giving away a classical output after the action is a further, separate [receipt problem](receipt.md). No secrecy claim follows from the material invariants.

The proof needs the stated mechanical coupling, the continuity of the organized faces, and, for repeated words, the ideal tracer law. Transferring an entire organizing surface, replacing the medium, adding arbitrary forces or compromising the verifier's physical measurement falls outside it. Nothing in the bare R equations proves those restrictions for humans.

## 7. Reproduction and prior work

~~~sh
python3 -I -B shared_trace.py > actual-shared-trace.txt
diff -u shared-trace-results.txt actual-shared-trace.txt
python3 -I -B first_origin.py > actual-first-origin.txt
diff -u first-origin-results.txt actual-first-origin.txt
~~~

Python 3.10+ and the standard library suffice. The bounds use rational arithmetic and the existing interval library. The stencil and word tests use exact predicates. Local relaxation and generation of the stirred sample coordinates use floating point. The predicates on the rounded samples use integers. The analytic proofs cover the stated histories. There is no hardware or Lean validation of the proposed material laws.

[Tovar et al., Figure 19 and Section 6.4](https://msl.cs.uiuc.edu/~lavalle/papers/TovCohBobCzaLav12.pdf#page=24) give the same commutator example and discuss higher winding numbers. [Boyland, Aref and Stremler](https://doi.org/10.1017/S0022112099007107) study material lines under planar stirring. [Petković et al.](https://arxiv.org/abs/1601.02643) study phase slips in physical rings. Their experiments illustrate why a barrier must be justified for any proposed material. They do not establish the surface law used here. No priority claim is made for winding, commutators or topological memory.
