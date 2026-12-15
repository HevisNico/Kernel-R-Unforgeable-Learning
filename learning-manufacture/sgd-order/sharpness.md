# Matching lower bounds with one removal and the same records

[Restart counts](restarts.md) · [One-step interval certificate](thresholds.txt) · [Paired replay check](check_deletion.py)

## Statement

Fix $d\ge1$. In each of $d$ epochs choose one positive real learning rate, constant for that epoch and fixed across all restarts. Observe one **post-deletion** probability on one fixed input for each initialization. Compare histories that use empirical batches and recompact separately within each epoch. The worst-case numbers of initializations for a universal almost-everywhere guarantee are

- $d+1$ to distinguish different normalized batch sequences simultaneously for every **shared** rate vector,
- $2d+1$ to distinguish effective histories when **each candidate** may use its own vector.

Each candidate uses at least one update per epoch and the epoch boundaries are fixed. The same counts hold for $d$ individual SGD steps with a free rate per step in the unrestricted catalogue problem. The [upper bounds](restarts.md#2-upper-bounds) are the usual dimension argument with $d$ or $2d$ continuous comparison parameters. Here we prove the matching obstructions inside SGD.

The lower examples have input dimension three, one hidden layer of two tanh units, two outputs, and one constant class label. Only the finite catalogue size needs to grow. The results are worst case over catalogues and architectures. No second observable, such as a score from the original run at a different rate vector, is assumed.

## 1. A separate pair of inputs for each index

Write $c_j=3j$ for $j=1,\ldots,d$. Give every input class 1. Use the points

$$
X(u)=(1,u,u^2),\qquad X_{j,s}=X(c_j+s),\qquad s\in\{-1,+1\}.
$$

The evaluation probe is the zero vector. For an initialization indexed by $i$ and orientation $\tau\in\{-1,+1\}$, choose hidden weights so that the two preactivations on $X(u)$ are

$$
\tau\,\operatorname{atanh}(1/2)(u-c_i),\qquad L((u-c_i)^2-2).
$$

These are linear forms on the three input coordinates. Both hidden biases start at zero. Use readout rows $(1,L)$ and $(0,0)$ and biases $(L,0)$. Every parameter trains. Take a large finite $L>0$.

At the pair indexed by $i$ the first hidden output is $\tau s/2$, and the second tends to $-1$. At every other pair the second preactivation is at least $2L$. There the class-1 gap is $2L+O(1)$ and the residual tends exponentially to zero. At the probe both initial hidden outputs are zero.

## 2. First consider one singleton per step

In history $s$ train on $X_{1,s},\ldots,X_{d,s}$ in order. With rate vector $t$ and initialization $(i,\tau)$, let $F_{i,\tau,s}(t)$ be the final logit gap at zero. On a compact neighborhood of $[9/5,2]^d$ we have

$$
F_{i,\tau,s}(t)-L\longrightarrow g_{\tau s}(t_i)
\quad\text{in }C^1\text{ as }L\to\infty,
$$

where $g_\pm$ are the [one-step functions](restarts.md#3-a-one-step-witness-for-both-lower-bounds). Here $C^1$ includes the first derivatives in **all** rates.

To verify this, take $d$ fixed. At all rows outside pair $i$, the residual and its rate derivatives are exponentially small up to polynomial factors in $L$. At pair $i$ the term $L+L\tanh(-L)$ vanishes in the limit, so its training probability converges to the one-step probability. Changes to the second hidden weights and bias, including their rate derivatives, are polynomially bounded factors times $e^{-2L}$, since the incoming gradient contains a saturated tanh derivative. The second readout weight can change by $O(1)$, yet the second hidden feature at the zero probe remains exponentially small, and multiplying it by $L+O(1)$ still gives a vanishing term. All other parameter changes are bounded. These bounds propagate by finite induction before and after the single active step, since all training inputs are bounded for fixed $d$. Subtracting the common $L$ leaves precisely the one-step formula.

## 3. Turn the same example into a deletion problem

Include $M$ distinct filler points $X(u)$ with $3d+3<u<3d+4$ and one additional point $X(0)$ that will be removed. Set the batch width to $B=M+2d-1$. The catalogue has $B+2$ points. In epoch $j$ the last group consists of the pair $X_{j,+},X_{j,-}$. The first group contains everything else, including the point to remove.

Before deletion the two histories have identical ordered sets of batches. At any common rate vector their entire training trajectories coincide. In history $s$ put $X_{j,-s}$ first in the last group. Delete the same point $X(0)$ from every epoch and close the gap. The first batch now contains every survivor except $X_{j,s}$. The second batch is the singleton $X_{j,s}$. Both updates use $t_j$. Every surviving example occurs once in each epoch in both histories.

The same $C^1$ limit holds as $M,L\to\infty$. In every large batch at most two rows belong to the pair indexed by $i$. They have total weight at most $2/B$. Every other row, including every filler, has a saturated positive second preactivation. To make the uniformity explicit, the second hidden incoming parameters stay within $O(P(L)e^{-2L})$ of their starts, for some polynomial $P$ depending on fixed $d$, also after one rate derivative. The coefficient $L$ in the second readout may amplify this error only polynomially. All remaining changes and their rate derivatives stay bounded. A large-batch update and its first rate derivatives are consequently $O(1/B)+O(P_1(L)e^{-2L})$ in the bounded coordinates. These estimates follow step by step from the mean gradient, with inputs uniformly bounded independently of $M$. The sole active singleton has a smooth limiting update on the bounded coordinates. Thus the finite number of large-batch updates does not alter the limit. The orientation, rate and amount of saturation of the other pairs need no limiting assumption beyond this construction.

## 4. A nonsingular collision persists at finite size

Let $t_*\in(9/5,2)$ be the root of $g_+-g_-$ and set $a=g_+'(t_*)$, $b=g_-'(t_*)$. The [rational inequalities](thresholds.txt) imply $a>b>0$.

For shared rates choose the $d$ initializations $(i,+1)$. The limiting vector of gap differences has coordinates $g_+(t_i)-g_-(t_i)$. At the constant vector $t_i=t_*$ its Jacobian is $(a-b)I_d$.

For separate candidate rates $p,q$, take both orientations for each $i$. The limiting pair of differences is

$$
(g_+(p_i)-g_-(q_i),\quad g_-(p_i)-g_+(q_i)).
$$

At $p_i=q_i=t_*$ each Jacobian block has determinant $b^2-a^2\ne0$. All variables in this argument are the same across the chosen restarts within each candidate.

In either case let $J$ be the invertible limiting Jacobian and $F$ the vector of differences at finite size. On a small closed ball about the limiting zero, $t\mapsto t-J^{-1}F(t)$ is a contraction for sufficiently large finite scales. Indeed $C^1$ convergence makes its derivative norm less than $1/2$ after shrinking the ball, and its displacement at the center smaller than half the radius. Its fixed point is a zero with invertible Jacobian. This proves an **exact** finite collision without needing the limiting network to be a legal initialization.

Finally the implicit function theorem lets *every initial weight and bias of every run* vary in an open neighborhood while preserving a solution in positive rates. Equal gaps give equal probabilities at finite scale. Failure therefore occupies positive Lebesgue measure in the full product space. Projecting onto any smaller number of initializations preserves an open set of failures. This establishes sharpness, including for the single-removal construction.

## Numerical checks and limits

[check_many.py](check_many.py) checks the direct construction through eight steps. [check_deletion.py](check_deletion.py) checks one, two and four epochs with 2,048 fillers, $L=10$, and a rescaling of the last two input coordinates compensated in the initial hidden weights. It checks matching pre-deletion outputs at common rates, then uses numerical root finding and a complex-step Jacobian on the full SGD calculation. See [many.txt](many.txt) and [paired.txt](paired.txt). A pilot with 512 fillers and four epochs put a shared rate near 2.01, outside the interval used for the limiting argument. No uniform finite cutoff is claimed.

The experiments are sanity checks. The analytic perturbation argument supplies exact existence. The construction is deliberately ill-conditioned in probability space, and the catalogue uses a single class. Neither typicality nor a practical precision guarantee follows.
