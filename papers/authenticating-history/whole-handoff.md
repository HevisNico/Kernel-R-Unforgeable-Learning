# Can the witness hand over all the original rings?

[Earlier ring result](material-continuity.md) · [Local action](beneficiary.md) · [Checks](whole_handoff.py) · [Expected output](whole-handoff-results.txt)

**Yes, in the model below.** The witness can give away the reader, every record and all 64 original rings. Even the original sockets can all move to a different frame inside the workspace. Yet, in a closed population, a different material frame cannot receive the first frame's local service. A single genuine ring can be on the wrong frame. Exact copies of the patterns are allowed.

There is a separate limit on control. If the witness can choose between two dates for a clean first use, a person absent at first contact can determine **when the two R cells actually change**, through a willing witness. The same two frames can receive the same action in both cases. This separates physical receipt from control even when every observation concerns a real physical event.

![One ring changes frames, then every socket is exchanged and all original rings are given away. The continuing frame retains the same word throughout.](whole-handoff.svg)

This is a new material proposal. The [previous theorem](material-continuity.md#3-why-all-four-fields-follow-the-same-sites) follows a ring through changes of links. Here rings are freely replaceable units. We ask which larger support receives the effect. The extra mechanics, the closed set of supports and the delivery interface are essential.

## 1. An anonymous support with replaceable storage

A stable **frame** is a connected component of ordinary sockets with the nearest-neighbour graph of an $8\times8$ periodic square grid. It has 64 vertices and 128 undirected bonds. Each socket holds one removable ring. No socket has an identifier available to the verifier. Names in the proof refer to material pieces over a single change. No correspondence of frames across changes is supplied.

Start with a fixed finite population of these components in a closed workspace. At a reconfiguration the same physical set of sockets can be redistributed into different components of the same form. No socket enters or leaves the workspace. Arbitrary spare rings may enter and leave. Entire new frames cannot be admitted for service. All reads and the local actuator operate on the actual components inside this workspace. The construction would give no origin guarantee at a desk that accepted an arbitrary outside assembly.

### Writing at first contact

For clarity take one occupied station and any number of idle frames. Use the [four velocities of the same face](shared-trace.md#1-what-is-given-to-the-verifier), with the original protected trigger and sign calibration. At $0^+$ the central derivatives indicate the four incident signs $s=(s_0,s_1,s_2,s_3)$. Use the [four writer gain changes](shared-trace.md#2-one-native-write-drives-both-memories) from the same episode as the reciprocal R preparation. Each writer drives the corresponding field in all 64 sockets of each of the two contacting frames.

Every ring has four cyclic fields of 128 planar vectors. They start at phase zero and unit magnitude. In field $j$ the write at progress $h$ imposes at site $l$

$$
1-h+h\exp(\pm\mathrm i s_j l\theta),\qquad \theta=2\pi/128 .
$$

Use the positive convention on the object and the negative convention on its witness. Maintain both actual contacts until the writers have closed, by time 1.255. All rings on either frame then carry the same four turns, respectively $s$ and $-s$. Other frames are blank. This requires an ideal public fan-out, mechanical work during enrolment and a consistent orientation for reading each ring. The gain equations specify the drive. They do not themselves provide the fan-out or measure a person's identity.

### A different mechanical law after release

After the write, constrain the vectors to the unit circle. The coordinates $q$ are their phases. For a ring $r$ write $d_{r,l}$ for the four signed principal angular increments on its link $l\to l+1$. Its word of turns is the integer vector

$$
m_r=\frac{1}{2\pi}\sum_{l=0}^{127}d_{r,l}.
$$

A vector can cross zero during the write. Afterwards, a seated ring may rotate and relax, or be removed entirely. Repair that changes a ring's internal wiring or replaces its contents is charged as an undocking.

Put $c=0.01$. For a stable configuration use the potential

$$
\begin{aligned}
V={}&\sum_{r,l,j}\big(|d_{r,l,j}|-0.05\big)_+^2\\
&+\frac{c}{128\theta^2}
\sum_{\{r,t\}\ {\mathrm{adjacent}}}\sum_{l=0}^{127}
\|d_{r,l}-d_{t,l}\|_{16}^2 .
\end{aligned}
$$

Here $x_+=\max(x,0)$ and $\|z\|_{16}^2=(\sum_j|z_j|^{16})^{1/8}$. Adjacency means a structural bond between the two sockets. Any cyclic offset in registering adjacent rings is allowed. Keep that offset fixed while bonded and charge a registration change as a bond release. Reversing a ring or permuting its fields counts as undocking. Each comparison uses just two links. There is no count of turns in the force law. The high power limits the cost of changing four coordinates together to $4^{1/8}$ times the cost of one equal change. The potential is continuously differentiable in the region used below, including at a zero difference.

Assume a recoverable, public mechanical reserve $R\ge0$. At release $V=0$ since $\theta<0.05$, and $R=0.101$ for the whole population. The reserve contains no information about the meeting. Between changes $R$ cannot increase. Use

$$
\dot q=-\nabla V+f,\qquad
f=\frac1N\sum_{i=1}^N g_i(t)\dot b_i(t),
\qquad \|g_i(t)\|_2\le0.06
$$

over **all** seated fields in the closed population of $N$ cells. There is no other positive work input after release. From the [native recovery cap and MARK rate](material-continuity.md#energy-from-the-native-rates), $0\le\dot b_i<16.79$ and $\int\dot b_i\le1.02$. With $H=V+R$, completing the square and using convexity gives

$$
\dot H\le\|f\|^2/4,\qquad
H\le0.101+\frac{0.06^2}{4}\,16.79(1.02)<0.117<12c .
$$

The integrated inequality includes the following rule at changes.

### Opening and closing

Allow any locally finite sequence of reconfigurations. Use a break-before-make mechanism. At the intermediate open state all structural bonds to be replaced in this change are released together, and all sockets whose rings will change are open together. Each released bond and each opened socket costs $c$ while open. Retain the nonnegative potential terms on the remaining seated rings and intact neighbour pairs. Each step from closed to open and back can trade potential against reserve, without increasing the sum of stored energies. No reserve enters with a spare. A newly seated ring must fit the energy budget. There is no restriction on the source of its data. Intact rings keep their actual vectors through the switch.

These are ideal switches with a specified intermediate energy. Sequential operations can recover and reuse the opening energy. Charging only the final state would be a different law. At every opening the number of changed structural bonds $a$ and opened sockets $b$ therefore satisfy

$$
a+b\le11.
$$

This does not limit the cumulative number of handoffs. The graph and simultaneous opening rules concern a mechanical implementation. Deriving these rules experimentally would be a separate task.

## 2. A frame keeps its word when every part can change

**Result.** At every stable state at least **58 of 64** sockets on each frame have exactly the same word. Across every reconfiguration each incoming frame has one outgoing component with at least 58 of its sockets. That component has the same dominant word. Thus one can define material continuation using structural bonds alone and prove that the word follows it.

### Why different turns cost an entire bond

The horizontal term implies $|d_{r,l,j}|<0.05+\sqrt{0.117}<0.4$. Thus no principal angle can wrap during continuous evolution, and the turn is constant until the ring is released. If two words differ, some coordinate of their difference has absolute value at least one. With $z_l$ the corresponding difference of local increments, the energy on the common bond obeys

$$
V_{rt}\ge \frac{c}{128\theta^2}\sum_l z_l^2
\ge \frac{c}{128^2\theta^2}\left(\sum_l z_l\right)^2
\ge c.
$$

The telescoping angle sums survive any cyclic offset. This also covers inserted rings with words outside the acquisition alphabet. Fewer than 12 structural bonds can join unequal words.

### A small cut on the periodic square

If a vertex set $S$ in one frame has $7\le |S|\le32$, its edge boundary has at least 12 bonds.

* If no row or column is full, let $r,t$ be the numbers of occupied rows and columns. Each contributes at least two transitions around a cycle. Thus the boundary is at least $2(r+t)\ge4\sqrt{|S|}$. It is even and $4\sqrt7>10$.
* If a row is full but no column is full, all eight columns are mixed and give at least 16 transitions. Exchange the directions for the other case.
* If both a row and a column are full, the complement has no full line. Apply the first count to the complement, of size at least 32.

Consequently any partition with at most 11 edges between parts has a part of size at least 58. Otherwise a part of size 7 through 57, or its complement, contradicts the boundary estimate. If all parts have size at most six, add parts until first reaching seven. The resulting union has at most 12 vertices, again impossible. This elementary edge count is included in full. For background on the geometry see [Bollobás and Leader (1990)](https://doi.org/10.1137/0403004), which studies neighbourhoods on the discrete torus.

The script independently computes the minimum edge boundary for every cardinality. For row sizes $w_i$ each partial row contributes at least two horizontal cuts. The vertical cuts number at least $\sum_i|w_i-w_{i+1}|\ge2(\max_i w_i-\min_i w_i)$. Both lower bounds are attained by sorting the row sizes and nesting left-aligned runs. Thus 12,870 sorted profiles suffice to check the minima for all $2^{64}$ subsets.

### Apply the same count twice

First partition by the exact words on seated rings. The bond estimate gives the dominant group. Next partition the sockets of an incoming component by which outgoing component contains each of them. Every bond between different parts was released. The same boundary estimate gives a unique material successor with at least 58 common sockets. Two distinct incoming frames cannot both own a majority of one outgoing frame. The finite populations have the same size, so the successor map is a bijection.

Of the incoming 58 or more sockets with the dominant word, at most six leave the successor and at most eleven have their rings released. At least $58-6-11=41$ carry that same word into the successor. This is more than half, so its dominant word agrees. Induction proves the claim without tracking the components or assuming the original word unavailable to anyone else.

The number 58 is attained for the stated arbitrary spare alphabet. On a uniform blank frame put regular rings of word $(1,0,0,0)$ on a $2\times3$ rectangle. Six sockets open at cost $6c$. The final boundary has ten bonds each costing exactly $c$. Both stages fit the initial reserve. This example does not require that the exceptional word be a valid four-sign contact.

## 3. Three physical handoffs

Use regular patterns for the examples. Their angular gradients vanish even at a boundary between different words. Each link derivative for a given ring is constant around the ring and cancels in consecutive differences at each site. Thus $f=0$ suffices for arbitrary waits between stable steps. One can perform the following changes after the protected R preparation.

1. **Hand over a genuine ring.** Exchange one witness ring and one blank ring on a different frame. Opening costs $2c$. The two frames now have eight unequal bonds in total. The potential is $8c\,4^{1/8}<0.096$, within the initial reserve. Each frame has its former word on 63 sockets. Reversing this exchange recovers the initial arrangement and, in the lossless example, its reserve.
2. **Hand over every original part.** Pair the 64 positions of the witness frame with those of an idle frame. In turn, exchange the two physical sockets at each pair of positions. Release their eight incident structural bonds and both docks, at cost $10c=0.10$. Give away both original rings and seat new public copies appropriate to the two positions. Reconnect the previous grid geometry with the exchanged sockets. The final potential is zero, so a reversible switch returns the reserve. Repeat 64 times. All original witness sockets are now in the other frame. All original rings can be in someone else's hands. No socket or ring had to retain its original place for the whole experiment.
3. **Present the collected parts.** Even if the recipient holds all of those rings and operates both R devices, the other frame still has its own dominant word. Reinstalling the rings in any legal sequence cannot change it by Section 2. A simultaneous replacement of all 64 rings would already cost $64c$. A brand new external frame assembled with the same patterns would be outside the closed population. No test of the final pattern alone could distinguish such an unrestricted replica.

| Situation | Peak stored cost required by the switch | Dominant votes after closing |
| --- | --- | --- |
| Move a genuine ring and receive a blank one | Less than 0.096 | 63 on each frame |
| Exchange two sockets and give both rings away | 0.100 | 64 on each frame |
| Insert six exceptional rings as a rectangle | 0.100 | 58 on the affected frame |
| Open all 64 docks at once | At least 0.640 | Exceeds the budget |

The costs above count strain and released connections, excluding unused reserve. The point of the second example is the difference between the set of old parts and the component reached through the actual changes. The station never checks the provenance of an individual ring.

### A decision with local delivery

Read both actual stable frames independently. Require the [live reciprocal test](paired-read.md#3-a-reciprocal-test-with-no-readout-of-internal-state) on the homologous physical rows for $s$, and a strict majority of the word $s$ on the object frame and $-s$ on the receiving frame. The orientation of each ring and the order of its fields are physically registered, with no privileged starting site. Reject a missing majority. The direct port monitoring, complete mandatory deliveries, closed R population, preparation through 162, absence of resets and the guard through local delivery are retained. Require the measured frames to remain stable through the action and direct the effect only to the measured receiving frame. A report, loose collection of rings or second device cannot substitute for the measured component.

A clean first test after quiet succeeds. Conversely only the initial contact's reciprocal rows can supply an accepted pair, and their recovery rates each rise by 0.30 across the return. The same two physical emissions must trigger at most one action. The frame words persist through this consumption. Since $s$, $-s$ and zero are distinct, the two majority components are exactly the continuations of the two contacting frames. This establishes local delivery under the stated rules. It gives no secrecy for the public words.

The reading tolerates vector error 0.1 at every site of an otherwise reliable ring. Each angular error is then at most $\arcsin(0.1)<0.11$. Adding two such errors to an increment of magnitude below 0.4 cannot reach a principal branch cut. Summing the measured increments cancels the errors. Even if 25 of the 64 complete ring reports per frame are arbitrarily wrong, at least $58-25=33$ correct votes remain. Count missing reports against the same budget.

## 4. Can someone else choose the actual first use?

The [earlier control result](beneficiary.md#4-application-to-the-first-witness) compares two assignments of control for identical observed histories. Here we can let an outside instruction alter a **measurable event**. The question is whether changing the instruction can change the outcome while the outside person remains absent from the acquisition and the test.

Fix one legitimate enrolment. Suppose the service permits the witness to select any of $k\ge2$ disjoint outcomes $E_1,\ldots,E_k$ by choosing a local policy. An outcome may specify a time window for an actual physical change. Include refusal and failure in the outcome space. A person absent at first contact can send a public instruction $i$ before isolation. The witness is willing to run the corresponding policy, including all its adaptive responses. No future messages are needed.

Let $P_i$ be the outcome law when the instruction is set to $i$, holding the enrolment and the law of exogenous noise fixed. Score only the physical outcome, excluding the instruction itself. Assume $P_i(E_i)\ge p$ for every $i$. This requires that the cooperative execution can use the same local behaviour as an authorized choice. It even allows the station to see the suggestion if a legitimate coincident choice remains eligible and the station cannot inspect unused policy branches. Define the maximum effect of changing the instruction by total variation,

$$
\delta=\max_{i,j}\sup_E |P_i(E)-P_j(E)|.
$$

Then the exact trade-off for this decision problem is

$$
\boxed{p\le \frac{1+(k-1)\delta}{k}.}
$$

For fixed $j$, the disjoint events give $1\ge\sum_i P_j(E_i)\ge p+(k-1)(p-\delta)$. Equality is possible by giving the requested outcome with probability $\delta$ and otherwise choosing uniformly among all $k$. This sharpness concerns distributions. It assumes no particular actuator.

For two choices with success probabilities $p_0,p_1$, even with a common source of physical randomness the probability that **both** counterfactual choices would take effect is at least $\max(0,p_0+p_1-1)$, by the union bound. There are two possible first uses of the same preparation in this comparison. There is only one use in any actual execution. Related work on counterfactual outcomes includes [Tian and Pearl (2000)](https://ftp.cs.ucla.edu/pub/stat_ser/R271-A.pdf). On properties comparing executions see [Clarkson and Schneider (2010)](https://doi.org/10.3233/JCS-2009-0393).

### The timing example in Kernel R

The [reciprocal schedule](paired-read.md#3-a-reciprocal-test-with-no-readout-of-internal-state) uses a public start $T\ge163$. **If the witness can request the date**, take $T=163$ or $T=200$ after a quiet preparation. In either clean test the two matching rows FIRE at age $0.666<f<0.667$. The return arrives at $T+f+5.57$. All six protected MARKs of that return lie inside

$$
(T+6.236,\ T+6.279).
$$

Both rows go from 0.18 to 0.48. The two possible windows are disjoint. A single prior instruction can therefore select the time of this physical change with $p=1$ and $\delta=1$. The outside person need never possess a ring. The location of the effect and the person selecting its time are different questions.

A station that fixes the only date independently removes this particular choice. If the witness can still choose participation versus abstention, the same argument applies to activation versus no activation under the corresponding availability assumptions. It would only show a power to enable or withhold service. It would not show the outsider physically received it.

**Limit.** An assembled continuing frame can itself be handed over, or a person can operate it on instructions. Consider a clean first test and keep the original two assembled frames, every port current, the physical observations and the station's random choices fixed. If a change of operator is allowed with those same inputs, every step of the decision remains identical by induction. Perfect service in one case gives acceptance in the other. Its sockets are a proposed material substrate. No observation here identifies a human being with that substrate. Even a verified human presence would leave the policy question if cooperation is allowed. A freely exportable result also remains subject to the [receipt argument](receipt.md). Thus the construction settles a question about handing over all original parts inside the stated workspace. It supplies no inviolable personal key.

### What would have to be measured?

The mechanical proposal makes independently testable predictions. A bench model would need to measure the work for releasing a dock or structural bond, the cost of a bond between different turns even after relaxation, and the total work available from all other inputs. Each exchange must pass through the specified open state. A mechanism that can slide through a change of neighbours without paying for the open connections would require a new estimate. The examples below check the mathematics under those hypotheses.

## 5. Reproduction

~~~sh
python3 -I -B whole_handoff.py > actual-whole-handoff.txt
diff -u whole-handoff-results.txt actual-whole-handoff.txt
python3 -I -B material_continuity.py > actual-material-continuity.txt
diff -u material-continuity-results.txt actual-material-continuity.txt
~~~

Python 3.10+ and the local standard-library files suffice. The checks cover the budget, the edge boundary estimate, actual sockets and bonds in the exchanges, the two physical windows and equality examples for the probability bound. They do not validate the proposed material in a laboratory or formalize this note in Lean.
