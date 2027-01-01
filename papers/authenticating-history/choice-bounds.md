# Can an action remember a choice and be independent of whoever chose it?

[Physical experiment](fixed-action.md) · [Earlier instruction bound](whole-handoff.md#4-can-someone-else-choose-the-actual-first-use) · [Checks](choice_bounds.py) · [Output](fixed-action-results.txt)

For the nine possible initial motions of the square, the relative output in the [fixed read](fixed-action.md#4-proof-of-the-unique-live-output) has the same distribution in every experiment. Now compare any two different motions under **the very same arrival**. Their outputs differ every time. Both facts hold together.

This note gives two finite results. First, the more accurately an action retains a freely selectable first motion, the more some prior instruction can change the action, even allowing refusal. Second, if all one knows is the outcome distribution under each instruction, there are sharp limits on what can be inferred about changes on the same realization.

## 1. Which counterfactual is meaningful?

Fix a physical model with a common exogenous input $Z$ and $m\ge2$ available instructions. Under instruction $i$, the cooperating witness can actually follow the corresponding policy. Let $Y_i(Z)$ be the resulting physical action in a finite alphabet, or $\bot$ for no action. Give exogenous inputs the same law under all instructions. Include any internal randomization in $Z$ with its structural interpretation specified. We need a physical reason to hold the same draw fixed. Equal marginal laws alone do not supply one.

We count a change only if **both actions complete** and they differ. Merely choosing to refuse is a separate power. Define

$$
\Delta=\max_{i\ne j}\Pr(Y_i\ne\bot,\ Y_j\ne\bot,\ Y_i\ne Y_j).
$$

The maximizing pair is chosen before seeing $Z$. There is no assumption that a verifier can run two histories on a single consumed device. Like [the exchange in PR 177](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/01ccd2ec320c5ffe348b90a1633a363a7daf986d/papers/return-continuity/continuity.tex#L171-L219), this quantity concerns interventions with an explicitly shared input. Here the comparison posits a fixed trigger, the same physical pair of long routes and the same two fluctuations on those routes for alternative motions. Their common split supplies the two copies within each run. These are separate conditions.

## 2. A sharp bound from recovery

Draw the instruction uniformly and independently of $Z$. Write $p$ for the probability of completion. Let $q$ be the best joint probability of completing and guessing the instruction correctly from the action and $Z$. This hypothetical reader can know all the exogenous input. Any actual decoder using only that information or less provides a lower bound on $q$.

On each realization let $k$ count completed instructions and $d$ count distinct completed actions. The best decoder can be correct on one instruction per different output. Thus $mp=\mathbb E k$ and $mq=\mathbb E d$. In particular $p/m\le q\le p$.

**Theorem.** Put $\theta=m(p-q)/(m-1)$. For $\theta<1$ put $\mu=m(p-\theta)/(1-\theta)$. For $0\le t\le m$ let $F(t)$ linearly interpolate the integers $F(j)=j(j-1)$. Then

$$
\boxed{\Delta\ \ge\ \frac{(1-\theta) F(\mu)}{m(m-1)}.}
$$

For $\theta=1$ the bound is zero. It is sharp over finite action rules with sufficient output labels. With no refusals the bound simplifies to $(mq-1)/(m-1)$. With exact recovery whenever an action completes it is $F(mp)/(m(m-1))$.

**Proof.** On a fixed realization let $n_1,\ldots,n_d$ be the positive output class sizes. The number of ordered pairs of different completed actions is $c=k^2-\sum n_i^2$. If $k>0$, this is smallest when one class has size $k-d+1$ and the others have size one. This follows by moving an item from a smaller class of size at least two to a largest class. Therefore

$$
c\ge(d-1)(2k-d).
$$

At $k=d=0$ use zero. To lower bound the average cost while retaining the two means, replace each point $(k,d)$ with the following mixture.

1. For fixed $d>0$ the displayed lower bound is affine in $k$. Interpolate between $(d,d)$ and $(m,d)$, using just the one point if $d=m$.
2. On the edge $k=m$ it is concave in $d$. Replace $(m,d)$ by a mixture of $(m,1)$ and $(m,m)$. The chord can only decrease this lower bound.

What remains is the point $(m,1)$ of cost zero and diagonal points $(j,j)$ of cost $j(j-1)$, including $(0,0)$. The mean difference $k-d$ fixes the mass at $(m,1)$ to be $\theta$. The remaining conditional mean of $k$ is $\mu$. Convexity of $F$ gives the asserted lower bound on the mean cost after division by $m(m-1)$. The largest pair probability is at least this average.

**Attainment.** With probability $\theta$ have all instructions complete with the same action. Otherwise choose a random size from the two integers bracketing $\mu$ with mean $\mu$, choose a uniform subset of that size, and complete precisely those instructions with distinct outputs. Include the subset and any output permutation in $Z$. Each ordered pair has the same probability of a change, so the bound is attained. A uniform random permutation of the labels can make the separate outcome laws identical. This sharpness statement is for the abstract class. The physical example below realizes its full-completion, exact-recovery endpoint.

For a version requiring only linear inequalities, the same bound is the maximum over integers $0\le j<m$ of

$$
\frac{2j m(mq-p)-j(j+1)(m-1-mp+mq)}{m(m-1)^2}.
$$

Each term is nondecreasing in $q$, justifying use of a certified lower bound from a decoder.

## 3. Nine motions and one physical sequence of fluctuations

Use the [rigid square](turn-memory.md#capacity-and-encoding) with oriented views. With translation $U\ne0$, sample radius $a_0$, spin $\omega$ and a suitable angular origin, the four normalized successive dot products are

$$
1-\rho\cos(\phi-j\pi/2),\qquad \rho=\sqrt{2}a_0\omega/|U|.
$$

At $\rho=0$ all four signs are positive. At $\rho=2$ take $\phi$ to be an integer multiple of $\pi/4$. The eight choices give four single negatives and four adjacent double negatives. No other word occurs since the two opposite products in each pair sum to two. Scaling the motion down by a common positive factor preserves its signs. In a geometry with initial interior clearance and freely controllable motions these nine starts can all remain in range and qualify with full transmission.

Give the same four orientations $R$ to every alternative motion $s$. The **relative pair labels** in the [four-cell read](fixed-action.md) are

$$
Y_s=s\odot R ,
$$

where the product acts separately on each view. For each fixed $R$, multiplication by it is invertible. Every two different words produce different completed labels. Thus $p=q=\Delta=1$. If $R$ is uniform over sixteen possibilities, each separate law of $Y_s$ is uniform. The side labels, which also give $s$, are excluded from this last statement. The [check](choice_bounds.py) evaluates all $36\cdot16=576$ comparisons.

At $m=9$, if each completed action permits exact recovery with $Z$ and the average completion probability falls to 0.9, some **fixed** pair of instructions still changes the action on at least 0.8 of all realizations. That number counts only changes between two completed actions. It says nothing about whether an outsider can predict or force a particular target without knowing the fluctuation.

This is why the time of the instruction matters. After a given first motion the fixed read makes the completed action independent of later orders. Demanding the same independence before a person can select the motion conflicts with retaining its effect. If a person cannot select those motions, use only the genuinely available policies in the comparison.

## 4. What separate trials can establish

Suppose interventions on fresh trials give all probabilities $p_i(y)=\Pr(Y_i=y)$ for completed labels $y$. Include refusals through the missing row mass. Consider

$$
B=\Pr(\text{at least two distinct completed labels among all instructions}).
$$

Here the two witnessing instructions may depend on the realization. Thus $B$ can be larger than $\Delta$. The following bounds are sharp over all joint laws with the stated marginals. A known physical coupling can narrow them.

### Minimum

The smallest possible $B$ is the least $b\in[0,1]$ for which nonnegative numbers $c_y$ satisfy

$$
\sum_y c_y\le 1-b,\qquad
\sum_y(p_i(y)-c_y)_+\le b\quad\text{for every } i .
$$

Indeed outside the event counted by $B$, all completions share at most one label. Let $c_y$ be the mass outside that event assigned to label $y$. Each instruction's excess over those masses must fit inside the event. Conversely reserve disjoint intervals of lengths $c_y$ outside a common interval of size $b$. On label interval $y$, let instruction $i$ complete with $y$ on mass $\min(c_y,p_i(y))$. Place the remaining completed masses for that instruction disjointly within the common interval. Fill all unused places with refusal. This constructs a joint law with changes confined to the common interval.

In particular, zero change between completed labels is compatible with the trials exactly when $\sum_y\max_i p_i(y)\le1$. This does not certify that the actual physical mechanism has zero change.

### Maximum

Put $r_i=\sum_y p_i(y)$, $c'_y=\sum_i p_i(y)$ and $T=\sum_i r_i$. Then

$$
B_{\max}=\min\left(1,\ T/2,\ T-\max_i r_i,\ T-\max_y c'_y\right).
$$

Each realization counted by $B$ requires at least two completed entries, one outside any named row and one outside any named column. This proves all four upper bounds.

For attainment let $b$ equal the stated minimum. If $b=0$ we are done. Build a flow network from a source to instruction rows with capacities $b$, from rows to labels with capacities $p_i(y)$, then to the sink with capacities $b$. Every cut has capacity at least $2b$. With two outer edges this is immediate. With zero or one outer edge the internal edges cost at least $T$, $T-r_i$ or $T-c'_y$, respectively, in addition to the outer capacity. By [max flow and min cut](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/maximal-flow-through-a-network/5D6E55D3B06C4F7B1043BC1D82D40764), take a flow of value $2b$.

Divide the flow by $b$ and set all individual edge capacities to one. The flow is a mixture of integral flows of value two. To see this, the undirected graph of fractional edges has no vertex of degree one, by integer balances. Find a cycle and perturb along it in both directions until an edge becomes integral in each case. The original flow is a convex combination of the two, and iteration terminates. Each integral flow selects two different instructions and different labels. Give these pairs disjoint intervals with total mass $b$ according to the mixture. Their assigned row-label masses fit within $p_i(y)$. Complete each row's residual marginal, including refusals, on its unassigned mass. This attains the upper bound. Mixtures give every intermediate value.

For example, with two instructions that always complete, each uniformly on two labels, the interval for $B$ is $[0,1]$. Equal and opposite pairings realize the two endpoints. Population frequencies alone cannot establish who controlled an individual action.

## Reproduction and context

Run the [joint reproduction commands](fixed-action.md#reproduce). The standard-library checks cover all integer completion profiles through nine choices and the finite motion comparison. The optional SciPy check compares both marginal bounds against direct optimization over the entire joint distribution for 316 small tables on a half-unit grid. These are checks on the derivations, with no inference about human intentions.

For related treatments of causal quantities from multiple possible outcomes see [Tian and Pearl](https://ftp.cs.ucla.edu/pub/stat_ser/R271-A.pdf) and [Frangakis and Rubin](https://www.biostat.jhsph.edu/~cfrangak/papers/preffects.pdf). No priority claim is made.
