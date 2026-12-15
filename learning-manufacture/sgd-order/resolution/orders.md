# Which histories separate at first or second order?

[Overview](README.md) · [Uniform bounds over epochs](spacing.md) · [Exact checks](check_exact.py)

## 1. Statement

Fix a finite catalogue of distinct input vectors with arbitrary fixed labels, a probe and a class. Use a fully connected network with at least one hidden layer, positive widths, trainable weights and biases, softmax cross-entropy and at least two classes. Each hidden layer uses tanh, sigmoid, softplus, SiLU or exact GELU. Observe only the chosen class probability $P$ at the probe. Work in real arithmetic.

We allow either a density on all initial parameters, or **all biases initialized to zero** and a joint density on the initial weights. In the latter case assume the catalogue contains neither zero nor an antipodal pair. There is no corresponding restriction on the probe. Biases train in both cases.

Write $g_i$ and $H_i$ for the gradient and Hessian of loss on row $i$. History $U$ takes the steps

$$
\theta_{t+1}=\theta_t-\eta\sum_i u_{ti} g_i(\theta_t).
$$

The coefficients are fixed and independent of $\eta$. For a batch of size $B_t$ and step size $\eta a_t$, $u_{ti}$ is $a_t$ times the multiplicity of $i$ divided by $B_t$. Define

$$
c_i=\sum_t u_{ti},\qquad M_{ij}=\sum_{t<s}u_{ti}u_{sj}.
$$

The first quantity measures the total weight of each row. The second counts weighted occurrences of row $i$ strictly before row $j$. Two rows in the same step contribute nothing to that step's internal order.

**Proposition.** Fix any countable family of finite histories. For almost every common initialization the following statements hold simultaneously for every pair as $\eta\downarrow0$.

| Comparison | Absolute difference of final probabilities |
|---|---|
| Different $c$ | $\Theta(\eta)$ |
| Equal $c$ and different $M$ | $\Theta(\eta^2)$ |
| Equal $c$ and equal $M$ | $O(\eta^3)$ |

The constants can depend on the pair, parameters and probe. This is equivalent to saying that the constant, linear and quadratic Taylor coefficients agree exactly when the two moment arrays agree. The proof of noncancellation works even for a single neuron in each hidden layer.

## 2. Why different arrays give different coefficients

Taylor expansion about the shared start $\theta$ gives the terminal parameters

$$
\theta_U=\theta-\eta v+\eta^2\sum_{ij}M_{ij}H_j g_i+O(\eta^3),
\qquad v=\sum_i c_i g_i .
$$

Indeed the first-order displacement before step $s$ is the negative sum of the earlier weighted gradients times $\eta$. Substitution into the gradient at step $s$ gives the ordered pairs above. The score therefore equals

$$
P(\theta)-\eta DP\,v+
\eta^2\left(\sum_{ij}M_{ij} DP\,H_jg_i+\tfrac12 D^2P[v,v]\right)
+O(\eta^3).
$$

The expansion is standard. What requires proof is that the scalar observation cannot cancel an entire nonzero array identically as a function of initialization. We show that the functions $DP\,g_i$ and $DP\,H_jg_i$ are jointly linearly independent on the allowed initial parameter space. Independence is a statement about functions. All evaluations at one start are just numbers.

### Hidden features

Choose one last hidden unit with values $h_i$ on the catalogue that are linearly independent over the rationals. We also require $1+f_*^\top f_i\ne0$, where $f$ is the whole final hidden vector and $*$ denotes the probe. Here is a construction.

Feed one path through the hidden layers. With free biases start from an affine projection of the inputs having distinct positive values. With zero biases use a linear projection having nonzero, pairwise distinct absolute values. The latter is possible by avoiding the finitely many hyperplanes orthogonal to the inputs and their pairwise sums and differences. Propagate this property up to the input of the last activation by small nonzero multipliers along the path. Each activation has nonzero derivative at zero. If its value there vanishes, first-order expansion preserves the distinct absolute values for small multipliers. Otherwise the outputs have one sign and are distinct by local strict monotonicity.

We can thus take $h_i=\rho(t z_i)$ with $z_i$ nonzero and of distinct magnitudes, scaling the affine projection itself when there is only one hidden layer. Set the other last preactivations to zero. For small $t$, the dot product condition holds by continuity at $t=0$. No nontrivial linear combination of the analytic functions $\rho(t z_i)$ vanishes identically. Otherwise $\sum_i d_i z_i^k=0$ at the infinitely many positive orders where the Taylor coefficient of the nonpolynomial $\rho$ is nonzero. Divide by the power of the argument of largest magnitude and take the limit along those orders to eliminate its coefficient, then continue. Exclude the countable union of zero sets for nonzero rational combinations to select $t$.

### A one-dimensional readout variation

Set every output weight and bias to zero except the weight $a$ from that unit to the observed class $r$. For $K$ classes the class probability at row $i$ is

$$
p_i(a)=\frac{\exp(a h_i)}{\exp(a h_i)+K-1}.
$$

The $p_i$ are algebraically independent over the rational function field $\mathbb R(a)$. Indeed the exponentials have this property. After clearing denominators a polynomial relation between them would be a sum of exponentials with distinct real exponents and polynomial coefficients. Divide by the largest exponential and let $a\to+\infty$ to eliminate its coefficient. The coordinatewise rational transformation to $p_i$ has a rational inverse.

Let $J_{i,k}$ be the full parameter gradient of logit $k$ at input $i$, and put $D_i=J_{i,r}-\bar J_{i,-r}$, with the bar denoting the uniform mean over the other classes. All logit gradients and Hessians on this line are polynomials in $a$. They are taken with respect to **all trainable parameters**, including parameters set to zero on the line. In particular

$$
DP=p_*(1-p_*)D_*^\top,\qquad
g_i=p_i D_i+\bar J_{i,-r}-J_{i,y_i}.
$$

The only quadratic term of $H_j$ as a polynomial in $p_j$ is $-p_j^2D_jD_j^\top$. To see this, the Hessian is the probability-weighted mean of logit Hessians minus the target logit Hessian, plus the covariance of logit gradients. The covariance equals the within-other-classes covariance times $1-p_j$, plus $p_j(1-p_j)D_jD_j^\top$.

Divide a putative linear relation by the strictly positive probe factor $p_*(1-p_*)$. This also works when the probe is a catalogue input. The monomial $p_i p_j^2$ occurs at degree three only in the term for the ordered pair $(i,j)$, with coefficient

$$
-(D_*^\top D_j)(D_j^\top D_i).
$$

For $i=j$ use $p_i^3$. At $a=0$ each inner product $D_x^\top D_y$ equals $K(1+f_x^\top f_y)/(K-1)$ because only readout derivatives remain. The construction with small $t$ makes these nonzero for every pair as well as for the probe. Algebraic independence now kills every ordered-pair coefficient. The remaining monomials $p_i$ then kill each first-order coefficient. This proves independence.

For a pair of histories with different $c$, the linear coefficient of the difference is a nonzero analytic function. When $c$ agrees the $D^2P$ term cancels, so different $M$ gives a nonzero analytic quadratic coefficient. Apply the real-analytic zero-set theorem on the allowed initialization space and take a countable union. This proves the proposition without the exact-history theorem.

## 3. One pass, a common prefix and finite precision

In one pass suppose each row occurs at exactly one step with positive weight. Then $M_{ij}=c_ic_j$ if $i$ is earlier than $j$ and zero otherwise. The arrays therefore give the ordered partition into nonempty batches and the weight of each row. Every distinct such history separates at order one or two. Adding identical preceding or following steps preserves the classification of the first difference when every step is scaled by $\eta$.

A common training prefix with its own fixed rates is also allowed for the full-density case. A single SGD map with any fixed finite rate has nonsingular derivative somewhere. Set all readout weights to zero, send the last hidden biases to $-\infty$ with bounded earlier layers and send one output bias to $+\infty$. The softmax covariance tends to zero, the hidden features stay bounded and the derivatives of the last activation tend to zero. Mixed logit Hessians involving the readout vanish in the limit and the remaining logit Hessians vanish at zero readout weights. Thus the loss Hessian tends to zero and the update derivative tends to the identity. Its determinant is analytic and nonzero almost everywhere. The inverse function theorem on a countable cover of regular neighborhoods shows that this map sends an absolutely continuous law to another such law. Iterate over the prefix. An arbitrary fixed prefix starting on the zero-bias subspace needs a separate argument.

For the [four hidden Digits batches](../digits.md), vary only the common rate of the last five compacted steps and work in real arithmetic. The seven rows in the short final batch each have weight $1/7$. The other rows have weight $1/8$. Thus only the last choice among eight determines $c$. All $8^4$ choices determine distinct $(c,M)$ pairs.

For a fixed generic start let a reported scalar be within $\epsilon$ of the computed real score. For the uniform distribution on the 4,096 choices, the **minimum mutual information** over all such reporting rules has three regimes as $\eta$ tends to zero. Write $a\ll b$ for $a/b\to0$.

| Reporting error | Minimum bits |
|---|---:|
| $\eta\ll\epsilon$ | 0 |
| $\eta^2\ll\epsilon\ll\eta$ | 3 |
| $\epsilon\ll\eta^2$ | 12 |

Indeed the finite set splits into eight equal classes separated at order $\eta$ and of within-class diameter $O(\eta^2)$. Inside each class the minimum gap is of order $\eta^2$. Disjoint error intervals force the corresponding information, and a common midpoint within each allowed cluster attains the lower bound. If the short final update is multiplied by $7/8$, all rows receive the same weight. The intermediate minimum becomes zero. These limits concern real training and arbitrary bounded reports, not a particular floating-point execution at rate 0.1.

## 4. An exact criterion across epochs

Use the same catalogue once in each of $E$ epochs, batch width $B$, with a possible short final batch of size $r<B$. Every step in epoch $e$ uses rate $\eta a_e$ for a fixed positive multiplier $a_e$. Consider all sequences of ordered batch partitions, identifying permutations internal to a batch. Assume at least two full batches per epoch.

**Criterion.** For generic initialization every distinct pair separates through degree two if and only if all subset sums of $a_1^2,\ldots,a_E^2$ are distinct.

Write $v_{ei}$ for the weight of row $i$ in epoch $e$, either $a_e/B$ or $a_e/r$. Given the two arrays, one knows

$$
c_i^2-2M_{ii}=\sum_e v_{ei}^2 .
$$

If there is a short batch, subtract $\sum_e a_e^2/B^2$ and divide by $1/r^2-1/B^2$. This gives the squared-weight subset sum for the epochs in which $i$ belongs to the short batch. Under the criterion every short-batch membership is therefore determined. The cross-epoch part $\sum_{e<f}v_{ei}v_{fj}$ of $M_{ij}$ is now known. Within an epoch the contribution involving a short-batch row is also known because that batch is last. What remains, multiplied by $B^2$, is precisely the squared-weight subset sum for epochs where both rows are in full batches and $i$ precedes $j$. This determines every ordered partition.

Conversely, fix two distinct epoch partitions $A,B'$ differing only in the full batches. They have the same row weights. For two subsets with equal squared-weight sum, put $A$ in the selected epochs and $B'$ elsewhere. The first arrays and cross-epoch terms agree. The within-epoch difference is the difference of the subset sums times the difference of the two unit-rate matrices, hence zero. This also applies to a restricted deletion family whenever it contains all concatenations of two such partitions.

**Geometric schedules.** If $a_e=q^{e-1}$ for any positive rational $q\ne1$, the criterion holds for every finite $E$. A collision would give a nonzero polynomial in $q^2$ with coefficients in $\{-1,0,1\}$. Remove any initial powers of the variable. Its constant and leading coefficients are then units, so the only possible rational roots are $\pm1$. This argument also works for irrational $q$ with positive rational $q^2\ne1$. It gives no lower bound on finite gaps by itself.

## 5. Constant rates can postpone separation arbitrarily far

Take three original batches of width two. Delete the first row in the first batch and compact. Exchange the two rows in the middle original batch to obtain alternatives $A,B'$. Choose distinct inputs and hard binary labels so the three compact batch means of the positive label are $(1,1/2,0)$ and $(1/2,1,0)$ respectively. For instance let the five survivors in order have labels $(1,1,0,1,0)$ in the first case. Both alternatives have the same total row weights.

Form two words $X_0=A$, $Y_0=B'$ and concatenate recursively as $X_{h+1}=X_hY_h$, $Y_{h+1}=Y_hX_h$. These are complementary Thue–Morse blocks. At constant rate $\eta$ their maps on parameters agree through degree $h+1$. Indeed the initial difference is $O(\eta^2)$. If two analytic maps agree through degree $d-1$ and both start at the identity, composing in opposite orders cancels their degree-$d$ difference, raising the order by at least one.

For a binary tanh network the first possible term really occurs. At zero parameters all weights and hidden biases remain zero. The output logit difference $z$ follows the exact rule

$$
z\longmapsto z+\eta(2\bar y-1-\tanh(z/2)).
$$

Allow $z$ to vary initially on this invariant line. The one-epoch first-order field is $V(z)=-3\tanh(z/2)$ and the coefficient of $\eta^2$ in $X_0-Y_0$ at zero is $-1/2$. Let $D_h(z)$ be the coefficient of order $h+2$ in $X_h-Y_h$. Expansion of the two compositions gives

$$
D_{h+1}=2^h(V'D_h-D_h' V),\qquad
D_{h+1}(0)=-\tfrac32\,2^h D_h(0)\ne0.
$$

The output probability multiplies this leading difference by $1/4$. Thus the gap is exactly of order $\eta^{h+2}$ for almost every initialization, by analyticity and the nonzero witness. The same six records and one fixed removal suffice for all $h$. This example explains why second-order effects alone cannot classify unrestricted repeated histories at constant rates.
