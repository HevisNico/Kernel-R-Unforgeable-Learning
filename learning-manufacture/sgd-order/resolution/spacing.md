# A sharp spacing criterion uniform in the number of epochs

[Overview](README.md) · [Second-order coefficients](orders.md) · [Interval checks](exact.txt)

## 1. The experiment and the quantifiers

Fix two ways of replaying one epoch, denoted by $A$ and $B$. Each uses the same finite catalogue once, with the same number $l$ of updates. Use the same step size $s$ for all updates of that epoch. Assume the total weight of each row agrees and the ordered batch partitions differ. For instance, take any six distinct inputs, form three pairs, delete the first row and exchange the two members of the middle original pair before compaction. Before deletion all trajectories agree. After compaction the first two updates change and the last singleton stays fixed.

At a parameter value $x$ the two epoch maps have expansions

$$
F_b(s,x)=x+sV(x)+s^2W_b(x)+O(s^3),\qquad b\in\{A,B\}.
$$

Let $P$ denote the scalar score and put $C(x)=DP(x)(W_A(x)-W_B(x))$. Assume analytic maps near the starting point $\theta$ with $C(\theta)\ne0$. For the [neural model and initialization laws](orders.md#1-statement) this holds almost surely, by the one-pass result. This assumption on the second-order coefficient is the only nondegeneracy needed for the positive results.

For each horizon $E$ choose a deterministic list of positive numbers $a_1,\ldots,a_E$ summing to one. The list may depend on $E$. Use rate $\eta a_i$ in epoch $i$. There are $2^E$ words of length $E$, choosing $A$ or $B$ independently each time. Write $Y_u(\eta)$ for the final probability of word $u$ from the common start. Consider the minimum gap

$$
g_E(\eta)=\min_{u\ne v}|Y_u(\eta)-Y_v(\eta)|.
$$

We seek positive $c,K,\eta_0$, **independent of $E$**, such that for every $E\ge1$ and every $0<\eta<\eta_0$,

$$
c\,\eta^2 2^{-E}\le g_E(\eta)\le K\,\eta^2 2^{-E}. \tag{1}
$$

The constants may depend on the network, data, probe, start and schedule family. The step sizes in this statement are real. No floating-point schedule is assumed to represent infinitely many distinct rates.

## 2. Sharp criterion

Restrict the schedule family to those satisfying

$$
D_i=a_i^2-\sum_{j>i}a_j^2>0 \qquad(1\le i\le E)
$$

at every horizon. Thus the squared rates are strictly superincreasing when read backwards. This restriction is substantive.

**Theorem.** Within this class, (1) holds for every experiment as above with nonzero $C(\theta)$ if and only if

$$
\inf_{E,i} 2^E D_i>0
\qquad\text{and}\qquad
\inf_{E,i} D_i/a_i^3>0. \tag{2}
$$

The first condition prevents small gaps in the quadratic approximation. The second keeps the local nonlinear error from reversing comparisons. If the second condition fails, one binary tanh experiment on six fixed rows has an open set of starting parameters with exact collisions at arbitrarily small positive $\eta$ as the horizon varies. These bad rates can depend on the start. The necessity is for a guarantee over the stated model class. A particular experiment may perform better.

### A uniform remainder estimate

For maps of the above form with nonnegative multipliers $r_j$ of bounded sum, the Taylor expansion of any composed score through degree three in their common scale $h$ has an $O(h^4)$ remainder uniform in word length, word and starting point near $\theta$. Its coefficients are uniformly bounded and locally Lipschitz in the starting point.

To see this, extend the finitely many local analytic maps to a complex ball about $\theta$ and a complex disk about scale zero. On smaller closed sets each step moves by at most $M|h|r_j$ since $F_b(0,x)=x$. A yet smaller ball of initial states and disk of scales therefore keep all compositions inside the common domain, by summing the displacements. The score is bounded there. Cauchy estimates on interior balls give the remainder and the coefficient derivative bounds, with the same radii for every word. One can apply this argument at the level of individual SGD updates too.

For two words with the same multipliers, write $d_j=1,-1,0$ according as their choices at $j$ are $(A,B)$, $(B,A)$ or equal. Their score difference from a common $x$ is

$$
h^2 C(x)\sum_j d_j r_j^2+O(h^3). \tag{3}
$$

All cross-epoch terms at degree two depend only on the common first-order field $V$. This proves (3) by composition. With $r_j=a_j$ the entire score range has length $O(\eta^2)$. Packing $2^E$ numbers into that range proves the upper bound in (1), **even without** the restriction on the squared rates.

### Sufficiency

Let $i$ be the first differing epoch. The shared prefix ends at some $x=\theta+O(\eta)$ uniformly, so $|C(x)|$ is bounded below for sufficiently small $\eta$. In the suffix use $h=\eta a_i$ and $r_j=a_j/a_i$ for $j\ge i$. The sum of these multipliers is bounded independently of $i,E$. Indeed $Q_j=\sum_{k\ge j}a_k^2$ satisfies $Q_{j+1}<Q_j/2$ and $Q_i<2a_i^2$, hence $r_{i+t}\le\sqrt2\,2^{-t/2}$.

Equation (3) now gives

$$
Y_u-Y_v=\eta^2 C(x)\sum_{j\ge i}d_j a_j^2+O(\eta^3 a_i^3). \tag{4}
$$

The signed sum has the sign of $d_i$ and magnitude at least $D_i$. By the second condition of (2) we can choose $\eta_0$ so that the remainder is less than half the leading magnitude for all suffixes. The first condition gives the uniform lower bound in (1). The scores are also strictly ordered by the lexicographic order of the choices, up to a common reversal. A global $O(\eta^3)$ bound alone would not prove this.

### Necessity of the first condition

Compare a common prefix followed by $A$ and then all $B$ against that prefix followed by $B$ and then all $A$. For each fixed horizon and cut the absolute difference divided by $\eta^2$ tends to $|C(\theta)|D_i$. Apply (1) and take the limit for each such pair. The lower-bound constant is common to all of them, proving the first condition.

### Necessity of the second condition

Use the [binary tanh example](orders.md#5-constant-rates-can-postpone-separation-arbitrarily-far) with compact positive-label means $(1,1/2,0)$ and $(1/2,1,0)$. Take all parameters initially zero. The initial local calculation below starts at the beginning of a suffix. We handle the prefix and an open neighborhood of starts afterwards.

At zero the network stays on the output-bias line. In terms of the logit difference $z$ one step of rate $s$ sends $z$ to $z+s(2\bar y-1-\tanh(z/2))$. For the two epoch maps at zero,

$$
F_A(s,0)=-s^2+s^3/4+O(s^4),\qquad
F_B(s,0)=-s^2/2+O(s^4).
$$

The common linear field has derivative $-3/2$ there. In particular $C(0)=-1/8$ for the positive-class probability.

Suppose along a sequence of cuts $D_i/a_i^3\to0$. Use the same pair of words as in the necessity proof above. Normalize the suffix so $r_i=1$, put $d_i=1$ and $d_j=-1$ for $j>i$, and write

$$
\gamma=\sum_{j\ge i}d_j r_j^2=D_i/a_i^2\longrightarrow0.
$$

From zero at the cut, the logit difference between the words is

$$
-\tfrac12\gamma h^2+L h^3+O(h^4),\qquad
L=\tfrac14\sum_{j\ge i}d_j r_j^3
+\tfrac34\sum_{j\ge i} d_j r_j^2\sum_{k>j}r_k .
$$

Indeed each quadratic displacement is multiplied at first order by $1-3hr_k/2$ at subsequent epochs. All intermediate logits start at order two. Passing to the probability multiplies both coefficients by $1/4$.

The first sum in $L$ is nonnegative since $\sum_{j>i}r_j^2<1$ and $r_j<1$ there. Write $T=\sum_{j>i}r_j$. The second sum is at least $T-(T-r_{i+1})\sum_{j>i}r_j^2\ge r_{i+1}$. Eventually there is a next epoch and $2r_{i+1}^2\ge 1-\gamma$, by dominance at $i+1$. Thus the cubic probability coefficient is uniformly positive while the quadratic coefficient is negative.

The uniform coefficient estimates above give a fixed neighborhood of zero in the **full network** where $C(x)$ stays negative, bounded away from zero, and every such cubic coefficient stays positive, bounded away from zero. A smaller open set of initial parameters keeps the shared prefix in that neighborhood for all sufficiently small $\eta$. The same reasoning restricts to initially zero biases. For either start law the resulting set is relatively open and has positive Lebesgue measure in its parameter space.

Take two total scales $\eta=c_1 D_i/a_i^3$ and $\eta=c_2 D_i/a_i^3$ for fixed sufficiently small $c_1>0$ and sufficiently large $c_2$. Both tend to zero. At these scales $h=c_j\gamma$, so the negative quadratic term dominates at the first scale and the positive cubic term at the second, uniformly for large enough cuts. The $O(h^4)$ term is negligible. By continuity an exact collision occurs in between. This completes the proof.

## 3. Optimal rates for the quadratic approximation

At fixed $E$ the first nonconstant word-dependent term in the score is proportional to the subset sums of $a_i^2$. Among **all** positive rate lists summing to one, their largest possible minimum spacing is

$$
\Delta_{\rm opt}=\left(\sum_{j=0}^{E-1}2^{j/2}\right)^{-2}.
$$

The unique maximizing list up to permutation has $a_i$ proportional to $2^{-i/2}$.

Indeed sort the squares as $w_1\le\cdots\le w_E$ and let $\Delta$ be the minimum spacing over different subsets, zero for any collision. The first $j$ weights alone give $2^j$ subset sums, so $\sum_{i\le j} w_i\ge(2^j-1)\Delta$. Set $v_i=2^{i-1}\Delta$. By concavity of the square root,

$$
\sum_i(\sqrt{w_i}-\sqrt{v_i})\ge
\sum_i\frac{w_i-v_i}{2\sqrt{w_i}}\ge0 .
$$

The last inequality is summation by parts since the partial sums of $w_i-v_i$ are nonnegative and the multipliers are decreasing. The left sum gives the bound, with equality only if $w_i=v_i$ for every $i$. Binary place values attain equality.

In decreasing order this optimizer has $D_i=2^{-E}/(\sum_{j=1}^E 2^{-j/2})^2$ for every $i$. At $i=1$ it violates the second condition of (2) as $E$ grows. Thus the exact optimizer of the quadratic approximation can fail even injectivity at arbitrarily small scales. [Integer interval checks](exact.txt) enclose opposite signs for seven horizons through 56, independently of the asymptotic argument.

## 4. Correcting geometric decay

Choose any fixed $\delta>0$ and $\beta>1$. Set

$$
w_i=2^{-i}+\delta 2^{-\beta i},\qquad
Z_E=\sum_{j=1}^E\sqrt{w_j},\qquad a_i=\sqrt{w_i}/Z_E .
$$

The normalizing factors are bounded above and away from zero, uniformly in $E$. Direct subtraction gives

$$
2^{-E}+\delta\left(1-\frac{1}{2^\beta-1}\right)2^{-\beta i}
\le Z_E^2 D_i\le 2^{-E}+\delta 2^{-\beta i}.
$$

Since $a_i^3$ is comparable to $2^{-3i/2}$, (2) holds **exactly for $1<\beta\le3/2$**. For $\beta>3/2$, take $i\to\infty$ and $E=\lceil\beta i\rceil$ in the upper bound. The threshold $3/2$ is thus sharp in this family. The numerical test takes $\beta=3/2$ and $\delta=1$. No data-specific tuning enters the schedule.

## 5. Reporting and training errors

For $E\ge2$ the minimum number of bits for a uniform floor grid on $[0,1)$ to distinguish every word with one observation under (1) is

$$
E+2\log_2(1/\eta)+O(1).
$$

Indeed a bin narrower than the minimum gap suffices. Conversely the $O(\eta^2)$ range meets at most $2+O(2^b\eta^2)$ bins at depth $b$, and $2^E-2\ge2^{E-1}$ for $E\ge2$. This latter counting argument holds for any normalized rates. An arbitrary additive reporting error can be tolerated up to a constant times $\eta^2 2^{-E}$. Half the actual closest gap lets two reports meet.

For the SGD experiment, allow a perturbation of Euclidean norm at most $\tau$ after **each** update. The worst-case scale for keeping all word outputs disjoint is

$$
\tau=\Theta(\eta^2 2^{-E}/E).
$$

Here is the argument for the two directions. While the states are in a fixed small ball, the amplification of errors over any suffix is bounded by $\prod_t(1+L s_t)\le\exp(Ll\eta)$ for a common Hessian bound $L$ and step rates $s_t$. Errors accumulate to at most $lE\tau\exp(Ll\eta)$ in parameters, and a bounded multiple of this in the score. For a sufficiently small constant in the stated scale, the bound keeps states in the ball by induction and leaves at least half the gap.

Conversely, take a closest pair and add the same scalar multiple $z$ of the unit vector along $\nabla P(\theta)$ after each step of the lower-scoring word. This direction exists since $C(\theta)\ne0$. For $0\le z\le K'\eta^2 2^{-E}/E$ and fixed $K'$, all states stay within $O(\eta)$ of $\theta$ for sufficiently small $\eta$. Each suffix derivative is $I+O(\eta)$ by the same product estimate. The derivative of the final score with respect to $z$ is therefore $lE(\|\nabla P(\theta)\|+O(\eta))$. Integrating and choosing $K'$ large enough reaches the higher score, by (1) and continuity. This concerns independent worst-case perturbations of the two runs. It is not a necessary bit count for a particular deterministic floating-point implementation.
