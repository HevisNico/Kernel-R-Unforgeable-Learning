# Can the four signs leave by different routes?

[First motion and material law](shared-trace.md) · [Reading a changing ring](turn-memory.md) · [Checks](material_continuity.py) · [Expected output](material-continuity-results.txt)

An object and a witness meet. Later the rings carrying their records can be cut into pieces, mixed with pieces of other rings and closed again. There is no list matching incoming rings to outgoing rings. Which ring, if any, continues the first contact?

**Result in a finite model.** After each permitted change the four signs of a contact stay together. The ring carrying them has a unique successor, identifiable in the proof even if all four fields are hidden. It is the outgoing ring that contains **more than half of the incoming sites**. With at most ten broken links per ring we prove a lower bound of 65 out of 128. For reassembly with at most two cuts per ring, the sharp lower bound for the energy class is 82. In particular a 64–64 division of the marked ring is outside that class.

The majority condition is a conclusion. The reassembly rule checks local connections, ring sizes and energy. It never consults an ancestry table. No site needs to survive the full history. The station only reads the final rings.

![Object and witness rings exchange an arc. The marked successor keeps at least 82 sites. An equal split would exceed the energy bound.](material-continuity.svg)

This result is conditional on a common material graph for the fields, limited changes of links, and a shared mechanical budget across carriers of the same field. We give those conditions explicitly. A person can still transfer the entire continuing ring.

## 1. What changes in the model?

### From the first motion to the material

Start with one object, one witness and any finite number of spare rings. A ring consists of 128 sites in a directed cycle. All sites carry the same eight planar fields, four for each role. They are separate physical components of a site. Every site moves with **all** its components. There is no permanent assignment of a ring to a role. In particular object, witness and spare rings can exchange parts.

At the protected trigger use the [four incident velocities](shared-trace.md#1-what-is-given-to-the-verifier) on a single rigid face. At $0^+$ the central derivatives of the selected R sources indicate the four incident signs $s_j$. The same signals drive the [four native writers](shared-trace.md#2-one-native-write-drives-both-memories). Start both destination fields for each sign at unit phase zero. Keep the same two faces coupled through time 1.255, by which point the write has finished. On the object, write a regular turn $s_j$ in object field $j$. On the witness, write $-s_j$ in witness field $j$. The only change to that transducer is the separation of the two destination fields. The remaining fields on both rings, and all fields on spare rings, are constant unit vectors. A constant phase may be public and arbitrary. There is no initial serial number or private value. The current at the trigger selects the signs. The later exposed gain changes finish writing them.

Keeping the two roles in separate fields matters. With opposite turns in a single field there would be zero total signed turn and twice the initial winding energy. The argument below would not apply.

### Evolution after the write

Fix **one** field across the whole population. The other fields obey the same conditions independently on the same graph. Denote the current successor of site $v$ by $P(v)$. The energy over all rings in this field is

$$
\mathcal E_P(u)=\sum_v \left(\tfrac12|u_{P(v)}-u_v|^2+
\tfrac14(1-|u_v|^2)^2\right).
$$

Choose a common release time at or after 1.255 in the single-head setup. Hold completed patterns fixed and maintain the original contacts through release. Only then start free evolution and allow reassembly. While the links are fixed, use $\dot u=-\nabla\mathcal E_P+f$ with the [closed population of R cells](shared-trace.md#3-what-keeps-a-turn-on-the-same-body) and

$$
f=\frac1N\sum_{i=1}^N g_i(t)\dot b_i(t),\qquad \|g_i(t)\|_2\le0.1.
$$

Here the norm covers **all rings together** for this field. This is stronger than allowing every ring its own full drive. One implementation in the model routes each cell's drive to a single ring at a time, with arbitrary switching. Another splits it with nonnegative weights summing to at most one. Neither needs to identify the marked ring. No independent forcing, new writer, reset or direct setting of a field is allowed.

### Material events

Allow locally finite ordered events. Every intermediate state must obey the rules.

* **Reassembly.** Keep the sites and their vectors. Change $P$ to another permutation $Q$ consisting of 128-cycles. A changed link has a tail $v$ with $P(v)\ne Q(v)$. Count those tails separately in each old ring and each new ring. Both counts must be at most $K$, with $2\le K\le10$. Each cycle of the target permutation $Q\circ P^{-1}$ must have length at most 24. This last condition allows arbitrarily many independent pairwise exchanges of link targets. Require $\mathcal E_Q\le\mathcal E_P$ in every field.
* **Renewal in place, if used.** Replace up to 63 sites in a ring at their same positions. Keep the others and their vectors fixed. Require nonincrease of that ring's energy per field and at least one retained site in every 33 consecutive positions. The [sampling theorem](turn-memory.md#the-sampling-theorem) preserves its turn. The limit of 63 here keeps a strict site majority also for this second type of event. The previous note allows larger changes when the ring correspondence is given.

Only the first operation is needed for the example of total material exchange in Section 4. In a reassembly, any unchanged directed link has exactly the same endpoint vectors on both sides. A swap of equal-length contiguous arcs from two rings has two cuts per ring and two transpositions of targets. The cut counts alone impose no upper bound on the length of the arc. We model instantaneous reconnection. There is no claim here about dynamics while chains stand open.

## 2. Why a turn can neither disappear nor branch

### Energy from the native rates

Put $\theta=2\pi/128$. Right after the write the energy in one field across all rings is $128(1-\cos\theta)$. The native MARK and cap estimates give

$$
0\le\dot b_i\le1.5(1.003)\,50\ln(5/4)<16.79,
\qquad \int\dot b_i\le1.02 .
$$

Since $\dot{\mathcal E}\le\|f\|^2/4$, convexity of the squared norm and nonincrease at events give the uniform bound

$$
\mathcal E\le128(1-\cos\theta)+0.01(16.79)(1.02)/4
<0.196997< B,\qquad B=0.197.
$$

There is no bound on elapsed time. The numerical margin is small. The script checks it with rational bounds on the logarithm, cosine and $\pi$.

### Local angular costs

Share half of each site potential with each adjacent link. For endpoint vectors $u,v$ let $e$ be the resulting link energy and $\delta$ its signed principal angle. By [Steps 1 and 2 of the sampling proof](turn-memory.md#step-1-an-energy-cost-for-a-change-of-angle), the endpoints have positive dot product, $|\delta|<0.8$, and

$$
e\ge\psi(|\delta|),\qquad \psi(t)=\cos t(1-\cos t).
$$

In brief, the link and the two full endpoint potentials sum to at least $1/2-u\cdot v$. With $c=\cos\delta>0$ the shared cost is bounded below by the minimum over $p\ge0$ of $p(1-c)+(1-p)^2/4$. The case $c\le1/2$ would already cost $1/4$. Otherwise the minimum equals $c(1-c)$ and forces $c>0.72$.

The tangents at $\theta$ and at $\pi/24$ support $\psi$ on $[0,0.8]$. The function is strictly convex up to 0.5. Beyond that point it increases. On $[0.5,0.7]$ each tangent is at most $(\pi/24)0.7<0.10<\psi(0.5)$, and on $[0.7,0.8]$ it is at most $(\pi/24)0.8<0.11<\psi(0.7)$. Here we used the nonpositive intercepts and $\psi'(t)\le t$ at both tangency points.

For a ring with nonzero winding $m$, the sum of absolute angles is at least $2\pi$. The tangent at $\theta$ gives the sharp energy floor

$$
E_{\mathrm{ring}}\ge\mu=128\cos\theta(1-\cos\theta)>0.15399 .
$$

A regular turn with radius $\sqrt{2\cos\theta-1}$ attains it. Since $2\mu>B$, at most one ring in this field can have any nonzero winding.

### Conservation at a change of links

Continuous evolution preserves each turn because its polygon misses zero. At reassembly consider one cycle of $Q\circ P^{-1}$ of length $q$. For its $q$ old and $q$ new links the lists of tails coincide and the lists of heads coincide up to permutation. The difference between the two sums of principal angles therefore belongs to $2\pi\mathbb Z$.

If the difference were nonzero the $2q$ absolute angles would sum to at least $2\pi$. Pad by zero angles to 48 terms. The supporting tangent at $\pi/24$ gives a combined cost of at least $48\psi(\pi/24)>0.407$. Yet the two complete states together cost less than $2B=0.394$. Thus every such difference vanishes. Summing proves conservation of the total signed winding. The bound of 24 is sufficient. No optimality claim is needed for it.

Starting from one signed turn we therefore have exactly one ring carrying that turn at every step. This argument alone would still allow the four fields to move to different rings.

## 3. Why all four fields follow the same sites

Fix one field and one reassembly. Call its marked rings before and after the event $A$ and $D$. Reverse the sign convention for the angles if necessary so that both signed sums are $2\pi$. Let

* $H$ count the directed links common to $A$ and $D$,
* $o$ and $p$ count changed links in $A$ before and $D$ after,
* $W=H+(o+p)/2$.

We prove $H\ge64$ for $K=10$ and $H\ge81$ for $K=2$. A proper nonempty subset of $H$ links of a simple cycle touches at least $H+1$ sites. For a full cycle all 128 sites coincide. This proves the claimed site majorities.

### A bound for a single link

For $|z|\le0.065$ set $C(z)=z^2/2+0.30z^4$. Then

$$
e\ge z\delta-C(z).
$$

To see this let $t=|\delta|$ and $a=|z|$. For $t\le0.5$ use $\psi(t)\ge q(t)=t^2/2-7t^4/24$ by the cosine bounds. This polynomial is strictly convex there. The minimum of $q(t)-at$ occurs at $s$ satisfying $s(1-7s^2/6)=a$. Since $q'(0.066)>0.065$, we have $s\le0.066$ and $s\le1.006a$. Completing the square gives $q(s)-as\ge-a^2/2-7(1.006a)^4/24\ge-C(a)$. For $0.5\le t\le0.8$, $\psi(t)>0.10>at$.

### Using the rings that carry no turn

A ring whose $k>0$ links change is cut into $k$ directed paths, allowing single sites. Each path is wholly contained in one ring on the other side. With $H>0$ at least one such path connects the two marked rings. Thus at most $K-1$ unmarked new rings share unchanged links with $A$, and at most $K-1$ unmarked old rings share unchanged links with $D$. An uncut ring simply persists.

Assign a coefficient $x>0$ to each of $A,D$ on its side of the event. Give coefficient $-y$ to the unmarked rings just identified, with $0\le y<x\le0.0325$. All other rings have coefficient zero. The sum of coefficient times signed angle over both states is $4\pi x$, because the unmarked rings have zero signed sum.

Use the average of the two states' energies. An unchanged link has full weight and takes the sum of its two coefficients as slope $z$. A changed link has half weight on its side and uses twice its coefficient as slope. Write $D_0=128-W$. The total cost subtracted from $4\pi x$ in the single-link bound is at most

$$
F_K(W)=W C(2x)+2D_0 C(x-y)+[128(K-1)-D_0] C(2y).
$$

Indeed the $H$ common marked links and $o+p$ changed marked links account for the first term. There are $256-2H-o-p=2D_0$ unchanged links marked on just one side. Each uses $x-y$. Together the selected unmarked rings on both sides have at most $256(K-1)$ link occurrences, of which $2D_0$ were just used. Each remaining occurrence costs at most $C(2y)/2$ when charged separately. This follows for an unchanged link by convexity, $C(u+v)\le[C(2u)+C(2v)]/2$, and directly for a changed link.

First use $y=0$. This case needs no counting of unmarked neighbours, so it holds even with $H=0$. In all rows of the next table $F_K$ increases in $W$ since $C(2x)+C(2y)>2C(x-y)$. If $W\le T$ then

$$
B>\tfrac12(\mathcal E_P+\mathcal E_Q)\ge4\pi x-F_K(T).
$$

Each row contradicts this inequality.

| Cut limit per ring | $x$ | $y$ | Excluded $W\le T$ | Lower bound on average energy |
| --- | --- | --- | --- | --- |
| Any up to 10 | 0.03142 | 0 | 72 | Above 0.19702 |
| 10 | 0.03147 | 0.00077 | 73 | Above 0.19736 |
| 2 | 0.03143 | 0.00688 | 82 | Above 0.19707 |

The first row proves $H>0$ since $o,p\le10$. The other two can now use the neighbour count. For ten cuts, $H>73-10=63$. For two, $H>82-2=80$. These are integer counts. The script also checks intermediate cut limits.

**Why this gives a common successor.** Every field on a given marked ring must continue on an outgoing ring containing at least 65 of its sites. Two distinct outgoing rings are disjoint, so there is at most one such ring. All four fields therefore continue together. The same count backwards excludes two distinct marked parents for one outgoing ring. Induction proves a unique chain of material majorities for each initial contact face, independently of names and of which operators now hold the devices. The station need not have observed the intervening exchanges.

## 4. Two checks on the meaning of the bound

### The two-cut threshold is attained

Use two rings. Give each a common pattern on a path of 45 links, starting at phase zero with signed slope $a=\pi/128$. Complete each ring by a path of 83 links. On one use slope $a+\pi/83$ and on the other $a-\pi/83$. Both close. The turns are 1 and 0. With unit radii their combined energy satisfies

$$
E\le45a^2+\tfrac{83}{2}\big[(a+\pi/83)^2+(a-\pi/83)^2\big]
=\pi^2(1/128+1/83)<0.19602.
$$

Exchange the 46 sites of the two short paths, including both endpoints. The fields at the exchanged positions agree. The two cuts on each ring redirect links, with no energy change. The new marked ring retains exactly the 82 interior sites of its old long path, with 81 common directed links. For all four positive incident signs use the same example in the four object fields. In each witness field interchange the paths of the two rings and negate all phases. The same exchange then attains the bound for both roles at once. This establishes sharpness for the **static class of two-cut events below $B$**. It does not show that the specific R drive reaches these patterns from the regular write. Nor is the 65-site bound claimed sharp for ten cuts.

### Every original site can leave

Here is a finite example from a regular write. Use a nonzero pure translation for four positive signs and identical nominal writers. Consider the object ring. Provide 128 spare rings. In the four object fields, spare ring $j$ is constant at phase $2\pi j/128$. All other fields on these rings and on the object are constant at phase zero. The spare phases are public, carry zero winding and cost zero energy.

After the write, exchange site $j$ of the marked ring with one site of spare $j$, for $j=0,\ldots,127$, in that order. The two sites have identical vectors in each field. Each step is a two-cut exchange with exactly 127 sites retained by the marked ring. At the end it has none of its original sites. Its turn and every sign survive. This example uses a finite stock of matched material.

**Positive time between exchanges.** The following admissible drive keeps each pattern fixed during 128 distinct exchanges. It also shows precisely which control of the coupling is being used.

1. Before preparation add as many isolated nominal R cells as the entire original cell population. These cells have no outgoing pulse connections. Give each a triple at 0 and another at 1.251. The [nominal laws](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) give the first FIRE at age between 0.666 and 0.667, followed by one unit in FAST. The first auxiliary cycle lasts $0.02+0.02+1.06+0.15=1.25$. The second triple has all three ports in protected MARK on $(1.271,1.291)$. Throughout that interval $\dot b_i\ge1.5(0.8)\,50\ln(5/4)>13$. The dose ends at $b_i=0.38$, below the cap. The nominal work bound is below 241 and the energy gate stays open.
2. Release the fields at 1.275. Until 1.285 use $g_i=2\nabla\mathcal E_P/\dot b_i$ for the added cells in each field, and zero for the others. Make the profile zero outside this interval or if its norm would exceed 0.1. On a regular turn of radius one the gradient is $2(1-\cos\theta)u$ and constant unit patterns have zero gradient. Thus its total norm is $\sqrt{128}\,2(1-\cos\theta)<0.028$. Each selected profile has norm below 0.005. Half of the population contributes, so $f=\nabla\mathcal E_P$. This holds on both sides of each exchange, using only the present vectors and links. The free rate is zero.
3. Make exchange $j$ at $1.275+0.010(j+1)/129$. All 128 dates are strictly inside the interval. Afterwards the usual energy bound applies with the full population counted from the beginning.

The construction uses ideal gradient feedback in the allowed transducer and instantaneous relinking. It supplies positive separation in model time. It gives no laboratory speed estimate.

## 5. What can be verified at the end?

Use the [reciprocal R rows](first-origin.md#4-writing-and-consuming-the-relation) of the same acquisition. Complete their protected preparation through time 162 and test at time 163 or later in the single-head version. On a clean first test the object and witness rings have the required opposite signs in the corresponding role fields. For acceptance require those actual field readings and the live homologous rows for that word. Keep the original closed population, direct port observations, compulsory deliveries, protected preparation and [local delivery guard](shared-trace.md#5-the-decision-including-delivery). Require the two rings to be mounted on actual measured faces at return and to stay intact and attached through the decision and the local effect. The graph supplies no spatial delivery guarantee on its own. The [sampling and error bounds](turn-memory.md#3-reading-through-arbitrary-faulty-reports) apply because each ring's energy is below 0.20. No material history log is an input.

Only the two majority continuations can supply those readings. The live test consumes the eligible pair of R rows as in the earlier proof. The material turns themselves persist. For multiple meetings in one closed batch one can allocate a separate set of eight fields per public rank, using the [ranked outputs](first-origin.md#2-a-rank-computed-by-r-during-the-first-episode) to route the four signs to the corresponding writers. Use four writers per rank per station. From the selected ranked FIRE for view $j$, route the sign through delay 1 to A or B of that rank's writer for $j$. For $S=2n$ a ranked FIRE before $S+0.670$ finishes this write by $S+2.925$. Keep the same actual contacts through delivery and completion. Use the same graph for all ranks, constant unit-vector initial states elsewhere and the same aggregate budget per field. Give every writer C at $S+16$ with outgoing emissions isolated to close unused writers at zero as in the [three-port write](turn-memory.md#how-r-selects-the-write). Hold the patterns and contacts through the common release at $S+17.255$. Maintain the protected reciprocal preparation through $S+162$ and test at $T\ge S+163$. Require the same rank and word on the physical rows and the measured fields. This costs storage linear in the batch size. The earlier compact encoding alone does not give a single turn per field across a population.

**What remains conditional.** The model treats a material site as a unit during an exchange and permits only the stated wiring changes and energy supply. The proof does not derive these conditions from a bare R cell. Real phase systems can slip. [Wright et al. (2013)](https://doi.org/10.1103/PhysRevLett.110.025302) induced phase slips in a toroidal condensate. [Oliinyk, Malomed and Yakimenko](https://arxiv.org/abs/1908.02468) modelled vortex dynamics during the merger of two rings. Neither result validates this proposed material.

**The distinction for a cooperative witness.** The theorem concerns the unique continuation of a record. The entire continuing ring can be given away. A cooperating witness can also act on another person's instructions with every measured trajectory fixed. In both cases the stated inputs to the verifier are unchanged when control changes. By the [delivery criterion](beneficiary.md#2-the-decision-must-cover-delivery), these observations cannot certify who controls the action. The theorem supplies neither key secrecy nor intransmissible human authentication.

## 6. Reproduction

~~~sh
python3 -I -B material_continuity.py > actual-material-continuity.txt
diff -u material-continuity-results.txt actual-material-continuity.txt
python3 -I -B turn_memory.py > actual-turn-memory.txt
diff -u turn-memory-results.txt actual-turn-memory.txt
~~~

Python 3.10+ and the local standard-library scripts suffice. The checks use rational arithmetic for the inequalities and exact phases in units of $\pi$ for the exchange examples. They complement the proof. They do not simulate the material dynamics or constitute a Lean formalization.
