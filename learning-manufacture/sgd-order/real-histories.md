# Identification with real update coefficients

[Overview](README.md) · [Initial proof for algebraic SGD](theorem.md) · [How many initializations?](restarts.md) · [Related work](prior-work.md)

This argument removes the arithmetic restriction on the update coefficients **at the level of response functions**. The distinction between one fixed rate and all possible real rates is essential. [The restart counts](restarts.md) state the separate almost-everywhere conclusions.

## 1. A response function and its parameters

Use the [catalogue, probe, class and analytic networks of the first proof](theorem.md#1-statement). The input vectors are distinct, the labels fixed, all layers train, and arithmetic is exact. Let $G_j$ denote the mean loss gradient with frequencies $\mu_j$ at evaluation point $\theta_j$. A history of length $T$ uses the rule

$$
\theta_t=\theta_0-\sum_{j<t}A_{tj}G_j,\qquad
1\le t\le T,\qquad A_{tj}>0\quad(0\le j<t).
$$

All entries of this triangular array can be arbitrary positive real numbers. Each $\mu_j$ can be any real probability vector on the fixed catalogue. The response $R_H(\theta_0)$ is the final probability of the fixed class at the fixed probe. The arguments of this function are the **initial weights and biases**. The history $H=(T,A,\mu)$ stays fixed.

**Proposition.** The function $R_H$ uniquely determines $H$. For fixed $T$, its differential with respect to the history coordinates has trivial kernel. More precisely, if a direction $(\dot A,\dot\mu)$ with $\sum_i\dot\mu_{ji}=0$ gives $\dot R_H(\theta_0)=0$ for every initialization, then $\dot A=\dot\mu=0$. Derivatives at zero frequencies use the analytic extension to signed frequencies of row sum one.

The response at a single initialization is still just a scalar. The proposition first compares two functions over *all* initializations. The measurable consequences require a separate argument.

## 2. Optimizers covered

For ordinary SGD, $A_{tj}=\eta_j$ for every $t>j$. For clarity, write out two momentum conventions. Start with $p_0=\theta_0$, $v_0=0$ and use

$$
v_{j+1}=\beta_j v_j-\eta_jG_j,\qquad p_{j+1}=p_j+v_{j+1},
\qquad \eta_j>0,\quad\beta_j\ge0 .
$$

For heavy ball take $\theta_j=p_j$. For lookahead momentum (a Nesterov convention) take $\theta_j=p_j+\beta_jv_j$ for $j<T$. In both cases return $\theta_T=p_T$. The heavy-ball array is

$$
A_{tj}=\eta_j\sum_{k=j+1}^{t}\prod_{\ell=j+1}^{k-1}\beta_\ell .
$$

For lookahead, add $\eta_j\prod_{\ell=j+1}^{t}\beta_\ell$ when $t<T$. The empty product is one, so even zero momentum leaves every required entry positive. This follows by summing the contributions of gradient $j$ to subsequent velocities. We identify the effective array. Different names or parameter conventions giving the same array are indistinguishable. Coefficients must be fixed across initializations. Adaptive gradient-dependent preconditioners are outside the statement.

## 3. Two scalar recursions

Suppose two histories have identical response functions, or that a first variation of one response function vanishes. We derive the same identity for two simpler recursions.

Use the [two-class limit and almost constant features](theorem.md#3-two-output-classes) of the initial proof. Keep the chosen class and one other class. The effective target $u_i$ is 1, 0 or $1/2$ according to whether the label is the first class, the second, or another class. Put

$$
a_{tj}=2(1+mc^2)A_{tj},\qquad
\bar u_j=\sum_i\mu_{ji}u_i,\qquad b_t=\sum_{j<t}a_{tj}\bar u_j,
$$

where $m$ is the last hidden width and $c$ the limiting activation. In the constant-feature limit the common gap of the two logits evolves as

$$
z_0=z,\qquad z_t=z+b_t-\sum_{j<t}a_{tj}\sigma(z_j).
\tag{1}
$$

For any $v$, the construction gives $\phi_i=\exp(v^\top\psi_i)$ with distinct $\psi_i$. Write $\bar\phi_j=\sum_i\mu_{ji}\phi_i$. The difference of the two readout initializations in the first proof, divided by its signed amplitude, tends at input $i$ to $\phi_i+D_t$, where

$$
D_0=0,\qquad D_t=-\sum_{j<t}a_{tj}\sigma'(z_j)(\bar\phi_j+D_j).
\tag{2}
$$

For completeness, at each evaluation point the readout gap is its initial gap plus the sum over $j<t$ of $2A_{tj}$ times the residuals at $j$ paired with the common initial feature kernel, up to $o(|q_L|)$. This is the same feature estimate as in [Sections 4–5](theorem.md#4-a-nearly-constant-last-hidden-layer), with finite sums of earlier gradients replacing one update. Taking the limit gives (1). Subtracting the two runs before rescaling gives (2). The known probe term is common. The limiting class probability is logistic in the final gap and has strictly positive derivative at finite real gaps. Thus equality of responses implies equality of both $z_T(z)$ and $D_T(z,v)$.

**Passing first variations through the limits.** In the suppressed-class limit all remaining parameters and their first history derivatives converge by finite induction. Suppressed probabilities and their first derivatives vanish, because the bias shift is constant in the history and its increments and their derivatives stay bounded. For the last hidden layer, the bounds on $\kappa_L$ in the first proof can cover *both* $|\rho'|$ and $|\rho''|$ on the same intervals. For GELU use $O_C((1+L^2)e^{-(L-C)^2/2})$. In every case $\kappa_L^2=o(|q_L|)$. Differentiate the finite gradient sums once along the history direction at fixed initialization. Readout values and their derivatives stay bounded. Hidden parameter changes and their derivatives are $O(\kappa_L)$ by induction, since each backpropagated hidden term includes a last activation derivative, and differentiation of that factor uses the bound on $\rho''$. Earlier layers have bounded first and second derivatives near their fixed initial values. Last hidden feature changes and their history derivatives are therefore $O(\kappa_L^2)$. The initial kernel does not depend on the history. Subtracting the two readout runs uses the smooth divided difference of logistic, including at equal arguments. The scaled-difference induction thus holds with one history derivative as well. If $\dot R_H$ vanishes identically, then $\dot z_T$ and $\dot D_T$ vanish identically.

## 4. A horizontal line with ordered intervals

We only continue the scalar recursions (1) and (2) to complex arguments. The trained network itself is evaluated on real inputs throughout the reduction. On the line $z=x+\mathrm i\pi$ we have

$$
\sigma(x+\mathrm i\pi)=g(x)=\frac{1}{1-e^{-x}},\qquad
z_t(x+\mathrm i\pi)=x_t(x)+\mathrm i\pi,
$$

$$
x_0(x)=x,\qquad x_t(x)=x+b_t-\sum_{j<t}a_{tj}g(x_j(x)).
\tag{3}
$$

These identities hold away from earlier zeros. The function $g$ decreases on either side of zero. It is negative on the left and greater than 1 on the right. At zero $g(w)=1/w+O(1)$ and $g'(w)=-1/w^2+O(1)$. At infinity along the real axis $g$ is bounded and $g'$ decays exponentially.

**Why real identities continue.** In the complex plane, exclude at each stage the inverse images of the logistic poles under the earlier gaps. Inductively the excluded set is closed and countable. Each new gap is holomorphic on the previous complement, is nonconstant since it is $z+O(1)$ along the real axis, and its inverse images of the discrete pole set are relatively closed and discrete there. The plane minus a closed countable set is path connected. For example, two allowed points can be joined through a third point off the countably many lines through either endpoint and an excluded point. The identity theorem therefore applies on the common complement for two histories, also to (2) and the first variations. No global meromorphic extension across the excluded points is needed.

Let $E_t$ be the zeros of $x_t$ outside all earlier zero sets. We claim the following.

1. Removing $E_0,\ldots,E_{t-1}$ leaves $2^t$ intervals. On each, $x_t$ is strictly increasing from $-\infty$ to $+\infty$ and has a simple zero.
2. In left-to-right order, the signs of $x_0,\ldots,x_{t-1}$ on these intervals run through all binary words of length $t$, negative before positive.
3. At a zero $a\in E_j$ every later $x_t$, $t>j$, satisfies
   $$
   x_t(x)=-\frac{a_{tj}}{x'_j(a)(x-a)}+O(1).
   \tag{4}
   $$

For $t=0$ the assertion follows from $x_0=x$. On an interval avoiding earlier zeros, differentiating (3) gives $x'_t=1-\sum_{j<t} a_{tj} g'(x_j)x'_j\ge1$. At an earlier zero only the term $g(x_j)$ diverges. All intervening $x_k$ for $j<k<t$ already diverge by induction, so $g(x_k)$ stays bounded. This proves (4), with positive numerator and strictly positive $x'_j(a)$. The left limit at that cut is $+\infty$ and the right limit is $-\infty$. At the two unbounded ends $x_t=x+O(1)$. Each interval is consequently split into two by one simple zero, in precisely the asserted order.

## 5. Identifying the scalar recursion

An identical terminal function must have the same cuts on this line. If a cut appeared on only one side, (4) would diverge while the other side stayed bounded. Thus $2^T-1$ gives the same length, including the empty history. The ordered cuts label their own levels. The middle cut is $E_0$, the middle cuts of the two halves form $E_1$, and so on. The additional zeros $E_T$ agree by equality of the terminal functions.

Suppose all rows before $t$ have been identified. Subtracting (3) at each common zero in $E_t$ gives

$$
\Delta b_t=\sum_{j<t}\Delta a_{tj}g(x_j(x)).
$$

If any coefficient difference is nonzero, choose the sign word matching the signs of those differences, with arbitrary choices at zero coefficients. The right side is strictly positive. The opposite word makes it strictly negative. Both occur at zeros of $x_t$, a contradiction. Thus the row and its offset agree. Induction identifies all $a_{tj}, b_t$. The triangular system for $\bar u_j$ also has nonzero diagonal.

## 6. Identifying the measures

On the shifted line replace $\sigma'(z_j)$ in (2) by $g'(x_j)$. For a fixed $v$, suppose $j$ is the earliest step with $\Delta\bar\phi_j\ne0$. At $a\in E_j$, earlier terms vanish in the difference and $\Delta D_j=0$. Every later $\Delta D_k$ is at most $O(|x-a|^{-2})$ by induction. Factors $g'(x_k)$ with $k>j$ decay exponentially in $1/|x-a|$ by (4). Consequently

$$
\lim_{x\to a}(x-a)^2\Delta D_T
=\frac{a_{Tj}\Delta\bar\phi_j}{x'_j(a)^2}\ne0,
$$

contradicting equality. Every $\bar\phi_j$ therefore agrees for every $v$. The functions $v\mapsto\exp(v^\top\psi_i)$ are linearly independent by restricting to a direction with distinct projections and comparing the largest exponential first. This forces equality of the individual $\mu_j$.

## 7. Full rank with respect to the history

Suppose the terminal variation is identically zero. At $a\in E_j$ for $j<T$, the earlier gaps and $\dot x_j$ are regular. Differentiating (3) for later rows shows that all later $\dot x_k$ are $O(|x-a|^{-2})$. Indeed the varied coefficient of $g(x_j)$ gives at most a simple divergence, the $g'(x_j)\dot x_j$ term gives at most a double divergence, and later derivative factors decay exponentially. In particular,

$$
0=\lim_{x\to a}(x-a)^2\dot x_T(x)
=\frac{a_{Tj}\dot x_j(a)}{x'_j(a)^2}.
$$

Thus $\dot x_j$ vanishes at every point of $E_j$, also for $j=T$ by the original identity. Induct on the rows. Once earlier variations vanish identically, evaluation at the zeros gives the same sign-word equations as in Section 5 with dots in place of differences. They imply $\dot a=\dot b=0$. Equation (2) now varies only through the feature means, so Section 6 gives $\dot\mu=0$. This proves the differential statement.

Strict positivity is used twice. Every earlier cut must survive in every later row, and its sign must give the stated boundary behavior. Arbitrary signed arrays, sparse arrays, gradient clipping and Adam are outside this proof. The shifted-line construction proves a functional identity result. It does not propose evaluating a trained model on complex training data.

## 8. Computational controls

[check_real.py](check_real.py) checks the shifted signs to depth five, compares the two velocity algorithms with the expanded arrays, and tests a non-SGD triangular array with three classes. That fixture has six coefficient coordinates and six independent frequency coordinates. A complex-step Jacobian at 25 synthetic initializations has smallest singular value above 0.005 in the chosen coordinates, and a centered finite difference checks a separate joint direction. These are sample checks of the derivation. They supply no general numerical conditioning bound.
