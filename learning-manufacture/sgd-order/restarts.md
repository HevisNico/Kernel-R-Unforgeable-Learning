# How many initializations are needed?

[Overview](README.md) · [Real-coefficient proof](real-histories.md) · [Prior work](prior-work.md) · [Rational check](check_thresholds.py)

Each experiment **retrains** from a new initialization. Every candidate history is evaluated at that same tuple of initializations, always using the same single class and probe. A history must keep its batches and hyperparameters across experiments. Repeated predictions from one fitted model do not count as separate experiments.

## 1. Sharp worst-case counts for ordinary SGD

Use the [analytic network and catalogue assumptions](theorem.md#1-statement) and arbitrary finite sequences of ordinary empirical batches. The initialization tuple has a density in the full product parameter space. Independence of full-density draws is sufficient. All probabilities in the theorem are exact.

| Which learning rates may be compared? | Generic number of initializations sufficient | Why |
|---|---:|---|
| A prescribed positive real schedule, or any **predeclared countable family** of such schedules | 1 | Countably many history pairs |
| Any positive real constant rate, the **same** for the two candidates | 2 | One jointly varying parameter |
| Any positive real constant rate per candidate, allowed to **differ** | 3 | Two jointly varying parameters |

The counts are sharp as **universal almost-everywhere guarantees** over this network class. The lower bounds need only one small network. They assert a positive-measure set of failures with one fewer initialization, not failure for every tuple. To see the trivial lower bound in the first row, zero observations cannot distinguish even two histories.

In the first row, the exceptional null set may depend on the prescribed family. In the second row, the good tuple works simultaneously for every common rate, even one chosen after seeing the tuple. The second row only separates different batch sequences *at the same rate*. The third row also distinguishes different rates on the same nonempty sequence. An empty history uses no rate. In counting histories, proportional replication of a batch is ignored.

**Many rates.** With $d$ freely chosen rates, one per epoch or one per step, the counts in the last two rows become $d+1$ and $2d+1$. The [general construction](sharpness.md) proves sharpness even for one deletion with the same records in both runs and one rate per epoch.

## 2. Upper bounds

Apply a standard analytic finite-experiment argument, related to [Sontag, Section 2](https://arxiv.org/abs/math/0111135) and [Amir et al.](https://arxiv.org/abs/2306.06529). The SGD-specific input is [functional separation](real-histories.md). We include the dimension argument because the difference between shared and separate rates matters.

Fix two discrete batch sequences. Let $p$ range over the admissible pairs of continuous hyperparameters in a chart of dimension $d$. Remove pairs describing identical effective histories. The difference $F(p,w)$ of their two responses at initialization $w\in\mathbb R^N$ is jointly real analytic. For each admissible $p$ it is not identically zero in $w$.

Consider the incidence set of $F(p,w_\ell)=0$ for every $\ell=1,\ldots,k$. At each such point and for each $\ell$, a derivative in $w_\ell$ of some finite positive order is nonzero. Choose one of minimal order and drop one differentiation. The resulting derivative is zero there, with a nonzero partial derivative in the dropped coordinate. For any fixed list of these choices the $k$ derived equations have independent gradients where those partial derivatives are nonzero. Their respective initialization blocks are disjoint. The implicit function theorem covers this part of the incidence set by countably many smooth patches of dimension $d+kN-k$. The derivative choices are countable. Projection to the initialization tuple therefore gives a Lebesgue-null set if $k>d$, by local Lipschitz continuity on the patches. Boundary parameter subsets can be included by analytic extension in the same chart.

Now take the countable union over all pairs of finite empirical batch sequences. The three rows use $d=0,1,2$ respectively. This proof also works for other analytic hyperparameter families when distinct candidates induce distinct positive arrays and measures. For example, a shared constant learning rate and a shared constant momentum coefficient in the specified heavy-ball rule give an upper bound of three for comparing different batch sequences. No matching lower bound for that case is claimed.

## 3. A one-step witness for both lower bounds

Consider two inputs $+1,-1$ with the same label, class 1 of two. Use one tanh neuron, train every parameter and evaluate the class-1 probability at the fixed probe 0. Take initial hidden weight $\operatorname{atanh}(1/2)$, hidden bias zero, readout weights $(1,0)$ and readout biases zero. Apply one SGD step on one of the two singleton batches.

At the training input $s\in\{+1,-1\}$ the hidden value is $s/2$. Let $r_s=1/(1+e^{s/2})$. With rate $t$, the output bias gap becomes $2tr_s$, the output weight gap becomes $1+str_s$, and the hidden bias becomes $3tr_s/4$. The new hidden weight does not enter the probe at zero. Thus the gap there is

$$
g_s(t)=2tr_s+(1+str_s)\tanh(3tr_s/4).
$$

The logistic function is strictly increasing, so equal gaps are equivalent to equal observed probabilities. The following bounds use only rational interval arithmetic, with $I=[9/5,2]$.

| Quantity | Strict enclosure |
|---|---|
| $g_+(9/5)-g_-(9/5)$ | $(-0.011,-0.010)$ |
| $g_+(2)-g_-(2)$ | $(0.099,0.100)$ |
| $g_+'(I)$ | $(1.25,1.4)$ |
| $g_-'(I)$ | $(0.6,0.85)$ |

[check_thresholds.py](check_thresholds.py) proves these enclosures using the exponential Taylor polynomial through degree 14. For $0\le x\le2$, the omitted tail is at most the first omitted term divided by $1-x/16$. The code bounds tanh by monotonicity using $\exp(2x)$. [check_real.py](check_real.py) independently evaluates the actual simultaneous gradient update at five rates in each of two networks.

**One initialization can fail for a shared rate.** The sign change gives a rate $t_*$ strictly inside $I$ with $g_+(t_*)=g_-(t_*)$. The two endpoint signs persist on an open neighborhood in the full initialization space. For each initialization in that neighborhood some shared positive rate gives a collision. The rate may change with the initialization.

**Two initializations can fail for separate rates.** Pair the preceding initialization with its reflection obtained by negating the hidden weight. This swaps the two gaps. At rates $(s,t)=(t_*,t_*)$ the two candidate histories agree in both runs. Their gap differences as functions of the two rates are

$$
(g_+(s)-g_-(t),\quad g_-(s)-g_+(t)).
$$

The Jacobian determinant there is $g_-'(t_*)^2-g_+'(t_*)^2<0$. By the implicit function theorem a pair of positive rates giving a collision persists for **every** initialization pair in a full-dimensional open neighborhood. The two batch sequences are distinct throughout. The reflected pair alone would have measure zero. The nonzero determinant is what turns it into a lower bound for a generic guarantee.

## 4. General finite experiments and stability

For a fixed length $T\ge1$ and catalogue of size $n$, the full [positive triangular family](real-histories.md#1-a-response-function-and-its-parameters) has

$$
D=T(T+1)/2+T(n-1)
$$

real coordinates. The first term counts the positive coefficients and the second the independent coordinates of the frequency vectors. Use the first $n-1$ frequencies in each row, filling the last by normalization.

For almost every tuple of $2D+1$ initializations, the vector of final probabilities is injective on the whole family, has differential of rank $D$ throughout, and is bi-Lipschitz in the history coordinates on every compact subset. This sampling principle is classical in form. See also [Grohs and Trödler, Theorems 2.8–2.9](https://arxiv.org/abs/2611.25867). The additional ingredient here is the [full-rank proof for the training histories](real-histories.md#7-full-rank-with-respect-to-the-history).

Indeed, pairs of distinct histories have dimension at most $2D$. For the derivative test apply the same incidence argument to the directional derivative with parameters a history and a unit direction, dimension $2D-1$. The derivative is nontrivial as a function of initialization by the full-rank result. The sample map is analytic on a neighborhood of each point, including simplex boundaries. On a compact set an unbounded inverse distance ratio would give pairs with a common limit by injectivity and compactness. Passing to a convergent subsequence of normalized secants would then give a unit vector in the kernel of the derivative at that limit. The forward Lipschitz bound follows from bounded first derivatives on the compact convex hull.

For a fixed list of empirical batches with only $T$ step sizes free, one can use $D=T$ for ordinary SGD. Countable unions handle comparisons between lists. The compact stability assertion uses a fixed coordinate chart. Constants depend on the chosen tuple, family and compact set. They can be extremely poor. This result gives no useful numerical precision guarantee by itself.
