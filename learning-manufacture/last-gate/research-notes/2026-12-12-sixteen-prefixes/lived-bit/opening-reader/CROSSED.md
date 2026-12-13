# A forced bit that makes the search repeat

*Proposed argument for the specific implementation in [reader.py](reader.py). The [generator](check_trials.py) has direct and split versions.*

## Result

For every integer $k\ge 3$ the split formula is satisfiable and forces its first variable to one. It has $118k+26$ variables and $374k+98$ clauses. If the reader goes straight to `lift` at the point where it now tries `join_triples`, it must learn at least $9^{k-1}$ conflicts. The join and shared-context passes recover the bit on this family in polynomial time. This comparison concerns the stated procedure, including its order of choices.

## The formula

Write $m$ for the mark and $s$ for an escape. Include $\neg s\lor m$ and $s\lor z_1\lor\cdots\lor z_k$. Group $i$ has two private triples of bits $A_i,B_i$. Include the disjunction of the three negated bits in each triple. Thus each triple needs at least one zero.

For every pair $a\in A_i,b\in B_i$ require $\neg z_i\lor a\lor b$. This is the direct version. In the split version introduce a different $d$ for each pair and use

$$
(\neg z_i\lor a\lor d)\quad\land\quad(\neg d\lor a\lor b).
$$

A zero from each triple forces $d=0$ at their intersection and then $z_i=0$. Hence $s=m=1$. Conversely, take these two ones, set every triple bit, $d$ and $z_i$ to zero and every padding variable to one. This is a model.

The padding implements a choice order using actual clauses. For a literal $v$, take $h$ fresh bits $p_0,\ldots,p_{h-1}$. Include $v\lor p_j\lor p_l$ for every $j<l$. Also include $\neg p_j\lor\neg p_{j+1}\lor p_{j+2}\lor p_{j+3}$ for even $j$, with cyclic subscripts. Use $h=8$ once for every triple bit, once for $\neg m$ and twice with disjoint pads for $s$. Use $h=6$ once for each split variable $d$. All ones satisfy every pad for either value of its input.

## Why the earlier passes stop on the split version

Every variable has both signs and at least four occurrences. The incidence graph is connected. All clause supports are distinct. A signed identity for the mark would need the top parity of a largest clause used in it to cancel. No other chosen clause contains that support. This also excludes parallel folds. The two sides of the mark have different private residual clauses, so neither literal list contains the other.

The only binary clause is $\neg s\lor m$. A single pin can propagate from $s=1$ to $m=1$ or from $m=0$ to $s=0$. Neither direction gives an equation valid for both pins. All other clauses still have at least two unset literals unless satisfied.

The shared-context rule would need an opposite occurrence of each literal of some clause with exactly the same remainder. In a negative triple the pair clauses have different private $d$ labels, and the pads are disjoint. The clauses with $\neg z_i$ can use only the global clause as its opposite, whose remainder occurs there alone. In $\neg d\lor a\lor b$ the opposite $d$ has either a private pad remainder or a remainder containing $\neg z_i$. Neither occurs with $\neg a$ and $\neg b$. The global clause has disjoint group remainders. The two ends of the binary clause have disjoint pads. In a pad, opposite occurrences of its private variables never supply a common remainder for the entire clause. This follows directly by deleting a literal from each of the cyclic rows and the padded triples. Thus the split version reaches the join.

## What happens if the join is omitted

All guards here are coordinate assignments. Projecting two conflicting guards is ordinary resolution. A failed trial starts with one violated clause. Whenever the current clause mentions a forced variable, replace it by the resolvent with its forcing clause, in reverse order. The result is a clause on voluntary choices. Starting from the falsifying values of that clause, unit propagation alone can reproduce a contradiction. To see this, undo the resolutions in reverse derivation order. If a resolvent is false, its two parents either conflict immediately or one forces the pivot and falsifies the other.

**Choice order.** Before the first success, every learned clause is positive, uses only $m,s$ and triple bits, and contains at least one of $m,s$. We prove this inductively.

At the root a unit on $m$ or $s$ already forces the mark. Otherwise the trial chooses $m$ first. At zero, $s=0$ follows. At one, all learned clauses still active contain $s$. If $s$ is not already forced, it is the next voluntary choice, set to zero. Indeed its two pads contribute $56\cdot8=448$ to its score, more than any other original score. Every active learned contribution to a competitor also counts for $s$.

While any triple bit is free its untouched pad contributes $28\cdot8=224$. The score of a free $z_i$ is at most $10\cdot16=160$. A free $d$ scores at most $15\cdot8+2\cdot16=152$. A private variable scores at most $9\cdot16=144$. These bounds use closure before every choice. An active unsatisfied clause then has at least two free literals. No pad coordinate is forced by fixing only its input. Once the triple bits are fixed, propagation already finds a conflict when $s=0$. Thus every remaining voluntary choice is a triple bit set to zero.

Only $m$ may be voluntarily one. Its negative occurrences are in inactive or unresolved pads, which cannot participate in a forcing reason or conflict. So the new clause is positive. It must contain $m$ or $s$, since the displayed model has every triple bit zero. This proves the induction.

**Counting lost possibilities.** Fix either value of $m$. Consider $9^k$ test assignments with that mark, $s=0$, all $z_i=0$, exactly one zero in each triple, $d=b$ for each pair and every pad bit one. Each satisfies every original clause except the global disjunction.

One learned clause eliminates at most nine previously surviving test assignments for this fixed mark. Indeed, falsifying it gives one common partial assignment on the voluntary variables. Follow the unit contradiction just proved. Until it uses the global clause, every step is forced on all previously surviving tests that falsify the new clause. If there are any such tests, the global clause must be used. At its first use at least $k-1$ of the $z_i$ are already zero. Only $\neg z_i\lor a\lor d$ can force such a zero. This fixes $a=0$ and $d=0$, hence $b=0$ in every surviving test. Therefore the locations of both zeros are fixed in at least $k-1$ groups. At most nine tests remain.

The search cannot return by finding a model while $s=0$. To force $m$ or $s$ at the root, a learned unit on one of them must be present. To force $s=1$ immediately after voluntarily choosing $m=1$, a learned unit on $s$ is needed, since all clauses containing $m$ are then satisfied or private pad clauses. Such a unit excludes every test with $m=0$. At most nine were excluded per conflict, proving the bound.

## How the reader avoids those trials

The two clauses using a given $d$ share $a$. Their resolvent is $\neg z_i\lor a\lor b$. The join adds all nine such clauses per group in one pass. For fixed $b$, the three choices of $a$ and the negative triple imply $\neg z_i\lor b$. The other triple then implies $\neg z_i$. The two triples can exchange roles.

In the generator the indices of all members of one triple precede those of the other. The sorted shared-context pass consumes all three rows or all three columns of each square first. Each step replaces disjoint sets of parents by shorter consequences. Unit substitution gives $s=1$, then $m=1$. There is no voluntary search on these examples.

The proof shows why 485 learned conflicts on the three-group control disappear. It supplies no bound of this kind on the residual search for arbitrary inputs.
