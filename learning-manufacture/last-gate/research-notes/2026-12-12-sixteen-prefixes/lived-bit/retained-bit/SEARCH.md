# Repeated conflicts in the published opening reader

*Proposed proof for review. The code under study is [reader.py](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/7c7250bb366a9d45f89f042dc18ffc02e1d72fd0/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/opening-reader/reader.py) at 7c7250b. All passes stay enabled.*

## 1. Statement

Let $G$ be a simple graph on $d$ vertices that cannot be colored with $r\ge2$ colors, but can be so colored after deleting any vertex. For each $k\ge1$ and either requested answer, [banks.py](banks.py) gives a satisfiable formula with that forced mark. The published reader learns at least **$d^k$ conflicts** before returning the mark. This also applies after compilation to the public M2 catalogue in Section 5 with its specified order. At fixed $G,r$, the number of lessons, ports and incidences is linear in $k$.

The proof uses the published choice heuristic, fixed value of non-mark decisions and projection of every forced choice out of learned conflicts. It tolerates any tie order in that heuristic. The earlier [crossed example](../opening-reader/CROSSED.md) needs the triple join to be omitted for its lower bound. Here that pass has no applicable pairs.

## 2. Formula and satisfying assignment

Write $m$ for the requested literal of variable 1, positive for answer one and negative for answer zero. Write $s$ for variable 2. Require $\neg s\lor m$. A group has a bit $x_{vc}$ for vertex $v$ and color $c$. For every edge $uv$ of $G$ forbid $x_{uc}$ and $x_{vc}$ together for each color $c$. There are $h$ distinct triggers $z$ in the group. Each has a separate ticket $p$ and the clauses

$$
\neg z\lor p,\qquad
\neg z\lor x_{v1}\lor\cdots\lor x_{vr}\quad(v\in V(G)).
$$

Put all $kh$ tickets around a cycle in creation order. Forbid adjacent tickets together and forbid each diametrically opposite pair. Each ticket has three neighbors. Finally require the single global clause

$$
s\lor\bigvee_{\text{all triggers }z}z .
$$

One true trigger would give a coloring by selecting one true option per vertex. Thus every trigger is false and $s=m=1$. These equations with all tickets and options zero extend to a model.

We use the score control from the earlier crossed example only at the two central literals. To pad a literal $v$ with an even number $L$ of private bits $q_i$, include $v\lor q_i\lor q_j$ for all $i<j$. Also include $\neg q_i\lor\neg q_{i+1}\lor q_{i+2}\lor q_{i+3}$ for even zero-based $i$, cyclically. All private bits one work for either value. Use 6 bits for $\neg m$ and $L$ fresh bits for $s$.

Set $u=2^{\max(0,5-r)}$. Choose the least even $h\ge12$ satisfying $hu>64$ and $h>d+32/u$. Choose the least even $L\ge10$ with $4L(L-1)>16(h+d-1)$. For the triangle this gives $h=12,L=10$. Its formula has $30k+18$ variables and $72k+70$ clauses before compilation.

## 3. Reaching the search

All variables have both signs, belong to the component of the mark and have at least four occurrences. Every clause has a distinct support. No parallel folds are possible. In any proposed nonempty signed identity, the highest-degree character of a largest selected clause cannot cancel against the other clauses, a constant or the one-bit target. The two sides of the mark leave disjoint, nonempty lists of different demands.

Single pins produce no contradiction and no other coordinate forced on both sides. A true option can exclude neighbors in its column. There remains at least one other color and an unset trigger in each affected demand. A true trigger forces its ticket and excludes neighboring tickets and thus their triggers. A false ticket excludes its trigger. A true ticket excludes its three neighbors and their triggers. None of these effects can exhaust the global clause. The central binary can force $m$ from $s$ or $\neg s$ from $\neg m$. No pad starts a propagation chain from one pin alone.

For the shared-context pass, opposite occurrences of two neighboring options of the same color have distinct row remainders. Opposite occurrences of two neighboring tickets have distinct trigger remainders. In a trigger clause the opposite occurrence of $z$ has the large global remainder, whereas the other opposite occurrences are binary. The global clause has no common opposite remainder across groups or with the central binary, even for one group. The two central pads have separate private variables. For a pad triple the opposite occurrence of its central literal is binary, and a negative occurrence of a private bit is in a four-literal clause. In a cyclic clause the two positive private bits have their only negative occurrences together in the next cyclic clause, leaving different remainders. No pair of triples has an opposite pivot and a common literal. Thus the full reader calls `lift`.

## 4. Counting the conflicts

### Which choices survive projection?

Before termination, the learned clauses use only positive literals from the list $m,s,x_{vc}$ across groups. Each contains at least one of $m,s$. We prove this invariant inductively.

At the start of a trial, any learned unit on $m$ or $s$ already forces the mark. Otherwise the mark is chosen first. If $m=0$ then $s=0$ follows. If $m=1$, every active learned clause contains $s$. Unless a unit on $s$ already existed, no further bit propagates at this point. The pad of $s$ contributes $8\binom L2$ to its score, more than the original score of every competitor. Each free option occurs in $h$ demands and at most $d-1$ binary exclusions. A trigger occurs in $d+2$ clauses and a ticket in four. Each unresolved clause contributes at most 16 after closure. A private bit occurs in at most $L+1$ clauses. Each active learned contribution to a competitor counts for $s$ too. Thus $s$ is chosen next and set to zero.

Private choices cannot create a conflict. With the central literal false, the first private zero forces all other bits of its pad to one, consistent with the cyclic clauses. With the literal true, successive zeros extend to all zeros. These bits communicate only with an already fixed central literal.

**No trigger or ticket is chosen voluntarily.** Until the first such choice, learned clauses do not mention either kind. A completely empty row forces every trigger of its group to zero. At closure, before any use of the global clause to force a trigger, a group either has all its triggers free or all zero. Tickets cannot start changing on their own. If the global clause forces the last free trigger while propagation is pending, a different trigger in its group was already forced to zero by an empty row. The same row contradicts this last trigger. Such a step cannot lead to another voluntary choice.

Consider a closed state with all triggers of a group free. At least one row has no true option, since otherwise the true options would give a coloring. Every such row has a free option. Let $w\ge u$ be the largest current score contribution of any one such row clause. A free option in this row scores at least $hw$. An individual trigger in this group scores at most $dw+32<hw$. A ticket scores at most $64<hw$. If there are no free groups the global clause already fails. This proves the claim regardless of tie order.

On a conflict the code eliminates all forced assignments in reverse order. On these ordinary clauses that operation is resolution with the unit reasons. The remaining literals are false on voluntary choices. All such choices except the mark are zeros. A negative occurrence of $m$ could only come from the private pad of $\neg m$, which never supplies a conflict or a reason outside its pad. Hence the new clause uses only the listed positive literals. It implies a valid restriction on every solution and must contain $m$ or $s$ because the displayed model has every option zero. This completes the induction.

### How many tests can one conflict remove?

Fix $m=0$ in literal notation, $s=0$, all tickets and triggers zero, and all private bits one. In each group independently leave a single vertex blank and use a fixed proper coloring of the remaining vertices, with one true option per colored vertex. There are $d^k$ such tests. Each satisfies every original clause except the global clause.

Consider the tests still satisfying all previously learned clauses that falsify a new one. If there are none the bound holds. Otherwise they share the partial assignment falsifying this new clause. From that assignment, unit propagation using earlier clauses can reproduce a contradiction. Indeed the learned clause is obtained by successively resolving the conflict with unit reasons. In reverse order, falsity of a resolvent forces the pivot from one parent and falsifies the other, or encounters a contradiction earlier.

Until the global clause is used, every propagated step holds on **all** the tests under consideration. This follows by induction from their satisfaction of every other original and earlier learned clause. A contradiction therefore has to use the global clause. At first use at least $kh-1$ triggers are already zero. No trigger or ticket occurred in the starting partial assignment or earlier learned clauses. The ticket clauses cannot start this propagation because no trigger or ticket is true on a surviving test. So each already forced trigger required an entirely empty row. As $h\ge2$, at least one such trigger occurs in each group. This fixes the unique blank vertex in every group. At most **one** test was removed.

No solution can be reached with $s=0$. A root unit on $m$ or $s$ excludes every test. Without one, the preceding choice argument sets $s=0$ again. Consequently at least $d^k$ conflicts must be learned. This counts learned failures, separately from the voluntary decisions made inside each trial.

## 5. From a formula to the public M2 input

Use `compile_three` to split long clauses into private chains. Repeat the last literal of a binary clause to get three slots. Use [the existing compiler](../check.py) with mark 1. Retain its dictionary insertion order, the ordered pair `A0,A1` and the last deletion `D`. Both successful original recordings exist independently of the answer.

Here is why the projected clauses really do reach the search of Section 4.

1. Deleting `D` forces the last-writer chain. Binary links put the slots of one variable on the same pair of complementary rails. In catalogue insertion order a `T` precedes its paired `F`. The private singleton on a literal port leaves a binary exclusion between a clause selector and the rail for falsifying that literal. Private `Z` singletons are fixed by their binary links. Each clause has three selectors after its two internal links contract. They each occur exactly twice with equal sign. Each rail variable occurs at least twice, including private chain variables. Thus [ports.py](../opening-reader/ports.py) recognizes the selector triples. After projection each clause is precisely the original triple up to names, with repeated literals merged by `guards`.
2. The readout adds four binary clauses on the opening, its intermediary and the marked variable. Each of the two consecutive links has its two complementary clauses. Parallel folding and substitution identify the opening with the mark. No ordinary support can duplicate a private chain fragment or readout link. Before contraction the intermediary occurs four times. The opening is protected.
3. Before private chain projection every fragment has a private name, except unsplit clauses whose supports are already distinct. The mark still has different demands on its two sides after the readout folds. No sign is pure. A private chain coordinate occurs in two clauses with opposite signs. Eliminating it joins the adjacent fragments, leaving all other original incidences intact. A partially joined chain still has distinct private ends, and a finished chain has its original unique support. Thus `small_steps` eliminates precisely the private chains. All original non-mark variables keep degree at least four. The extra readout only introduces the two folds above. The ordering of the surviving non-mark names has no effect on the strict score comparisons.
4. The construction in [the parent note](../README.md) preserves exactly the live openings. In the triangle case there are $84k+76$ triples, $1,680k+1,531$ ports and $1,848k+1,686$ lessons. The public bound is exponential in the number of lessons at fixed graph. With binary names in a bit serialization, the bound is superpolynomial in the input length.

The catalogue order matters because complementing an unmarked coordinate changes which value `lift` tries first. The claim does not quantify over all reorderings. The new exclusions are also tested with shuffled names and orders. No claim about arbitrary SAT algorithms follows.
