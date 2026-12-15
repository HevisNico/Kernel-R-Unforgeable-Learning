# A single exact probability separates SGD histories

[Overview](README.md) · [Consequence for deletion](deletion.md) · [Finite precision](digits.md)

This is the initial proof for algebraic frequencies and rates. A [second proof](real-histories.md) allows general real coefficients at the level of response functions. The [restart counts](restarts.md) explain the effect of uniform quantifiers over the learning rates.

## 1. Statement

Fix a finite catalogue of **distinct input vectors** $x_1,\ldots,x_n$ in $\mathbb R^d$, each with a fixed class label $y_i$. Fix one probe $x_*$ and one class $r$ before drawing the initialization. The probe may be a training input. There are $K\ge 2$ classes.

Use a fully connected network with at least one hidden layer, arbitrary positive hidden widths, trainable weights and biases throughout, and a linear readout followed by softmax. Each hidden layer uses one of tanh, logistic sigmoid, softplus, SiLU or exact GELU. All arithmetic in this theorem is real.

A **history** is a finite sequence of pairs $(\eta_t,\mu_t)$, indexed from $t=0$. Each $\eta_t$ is a positive real algebraic number and each $\mu_t$ is a probability vector with nonnegative real algebraic entries on the catalogue. This includes rational learning rates and ordinary batches with repetitions. One step updates all parameters simultaneously by

$$
\theta_{t+1}=\theta_t-\eta_t \sum_i \mu_{ti}
\nabla_\theta [-\log p_\theta(y_i\mid x_i)]_{\theta=\theta_t}.
$$

There is no other update, randomness or optimizer state. A batch is represented by its **normalized** frequencies. Both permuting a batch and replicating all of it the same number of times preserve those frequencies. Epoch boundaries have no effect unless they change the updates.

**Theorem.** Outside a single Lebesgue-null set of initial parameter vectors, the map

$$
H\longmapsto p_{\theta_{\mathrm{end}}(H)}(r\mid x_*)
$$

is injective on *all* such finite histories starting at that same parameter vector. Lengths, rates and batches may all vary. In particular this holds almost surely for any joint initialization law with a density on the full parameter space.

Equality of histories here means equality of the ordered sequence of rates and normalized measures. The theorem makes no claim about identifying an unknown initialization or about computing the inverse efficiently. It supplies no accuracy threshold for a rounded score.

## 2. How the proof works

For each fixed history the final probability is real analytic in the initial parameters. This follows by composing finitely many analytic updates. The histories are countable. By the [zero-set theorem for real analytic functions](https://arxiv.org/abs/1512.07276), it suffices to show that two histories with **identical functions of initialization** are equal. We may therefore compare any families of initializations, including ones confined to lower-dimensional sets. These families are witnesses used in the proof. A user of the trained model has no need to run them.

We first reduce the comparison to two output logits. Next we make the last hidden features nearly constant and compute the first variation that still depends on the examples. Two limits of this variation give two nondecreasing cumulative coordinates for each step. Their sum records elapsed learning rate.

## 3. Two output classes

Pick another class $s\ne r$. Send only the initial biases of all other classes to $-R$, then let $R\to\infty$ at fixed remaining parameters and fixed history. On any finite list of inputs and any finite run, the remaining parameters and the increments of the suppressed biases have finite limits by induction. Indeed, output residuals are bounded, the other weights and features at the current step converge, and backpropagation uses output weights and residuals. The diverging biases enter it only through softmax. The suppressed probabilities converge to zero even on examples of the suppressed classes.

In the limit the observed probability is $\sigma(z)$, where $\sigma$ is logistic and $z$ is the logit of $r$ minus that of $s$. Equality of final probabilities therefore gives equality of final gaps. Set

$$
u_i=\frac{1+\mathbf 1_{y_i=r}-\mathbf 1_{y_i=s}}2.
$$

The residual for the difference of the two readout rows is $2(u_i-\sigma(z_i))$. The other readout rows can still affect hidden updates. We bound all of those updates below.

## 4. A nearly constant last hidden layer

Choose initial lower layers giving pairwise distinct vectors $\psi_i$ just before the last hidden layer. With one hidden layer use $\psi_i=x_i$. For additional layers a linear projection can separate a finite set. A bias and a small nonzero scaling put its values in an interval on which the next activation is strictly monotone. Repeat along one neuron per layer. Include the probe when bounding this finite set, allowing coincidence with a catalogue point.

Write $m$ for the last hidden width. For any fixed vector $v$ set all $m$ incoming rows and biases of that layer to give the same preactivation $b_L+a_L v^\top\psi_i$, where $L\to\infty$. Write $\phi_i=\exp(v^\top\psi_i)$, also for the probe. For each activation $\rho$ the table gives

$$
\rho(b_L+a_L t)=c+q_L e^t+o(|q_L|)
$$

uniformly on bounded $t$. The amplitude $q_L$ is signed.

| Activation | $b_L$ | $a_L$ | $c$ | $q_L$ |
|---|---:|---:|---:|---:|
| tanh | $L$ | $-1/2$ | 1 | $-2e^{-2L}$ |
| Logistic sigmoid | $-L$ | 1 | 0 | $e^{-L}$ |
| Softplus | $-L$ | 1 | 0 | $e^{-L}$ |
| SiLU | $-L$ | 1 | 0 | $-L e^{-L}$ |
| Exact GELU | $-L$ | $1/L$ | 0 | $-e^{-L^2/2}/\sqrt{2\pi}$ |

The first four rows follow by expansion. For GELU use $\rho(x)=x\Phi(x)$ and the Gaussian tail estimate $\Phi(-u)=e^{-u^2/2}(1+O(u^{-2}))/(u\sqrt{2\pi})$ for $u\to+\infty$.

**Why full training is allowed.** For any fixed $C$, let $\kappa_L$ bound $|\rho'|$ on $[b_L-C,b_L+C]$. In each row we may take $\kappa_L^2=o(|q_L|)$. For GELU use $O_C((1+L)\exp(-(L-C)^2/2))$. For tanh, sigmoid, softplus and SiLU the respective bounds are $O_C(e^{-2L})$, $O_C(e^{-L})$, $O_C(e^{-L})$ and $O_C((1+L)e^{-L})$.

Choose $C$ with slack for the finite initial inputs and probe. The readout weights stay bounded over a fixed finite history since its features and residuals are bounded. Gradients of the last hidden weights and biases are $O(\kappa_L)$. Earlier gradients have the same bound because the incoming rows are bounded and the lower network has bounded derivatives in a neighborhood of its fixed parameters. Inductively, all hidden parameter changes and last hidden preactivation changes are $O(\kappa_L)$, so the chosen interval still suffices for large $L$. By the mean value theorem, every last hidden feature moves by $O(\kappa_L^2)=o(|q_L|)$ over the run. All constants here may depend on the fixed history and fixed remaining parameters.

## 5. First variation of the gap

Use two initializations indexed by $A\in\{0,1\}$. In row $r$ of the readout put weight $A$ on the first last-layer neuron, zero elsewhere, with bias $z-Ac$. Set the remaining readout weights and the bias of $s$ to zero. The other biases have already been sent to $-\infty$ in Section 3. The initial gap on input $i$ is $z+Aq_L\phi_i+o(|q_L|)$.

Let $h_i^0$ be the initial last hidden vector, the same in both runs. Put $K^L_{ij}=1+\langle h_i^0,h_j^0\rangle$. The 1 is the readout bias contribution. Section 4 permits using these initial features in both the readout update and the next evaluation up to $o(|q_L|)$, with the current residuals. Thus for either run, including $i=*$,

$$
z^A_{t+1,i}=z^A_{t,i}
+2\eta_t\sum_j \mu_{tj}(u_j-\sigma(z^A_{t,j}))K^L_{ij}
+o(|q_L|).
$$

Both runs converge at every input to the same scalar recursion, with $p_t=\sigma(z_t)$,

$$
\lambda_t=2(1+mc^2)\eta_t,\qquad
\bar u_t=\sum_i\mu_{ti}u_i,\qquad
z_0=z,\qquad z_{t+1}=z_t+\lambda_t(\bar u_t-p_t).
$$

Subtract the two updates and divide by $q_L$. The kernel is common to the two runs and tends to $1+mc^2$. By induction and differentiability of logistic the limit exists and satisfies

$$
\delta_{t,i}=\lim_{L\to\infty}\frac{z^1_{t,i}-z^0_{t,i}}{q_L}
=\phi_i+D_t,\qquad D_0=0,
$$

$$
D_{t+1}=D_t-\lambda_t p_t(1-p_t)(\bar\phi_t+D_t),
\qquad \bar\phi_t=\sum_i\mu_{ti}\phi_i.
$$

The probe term $\phi_*$ cancels when comparing histories. Identical functions of initialization imply identical final corrections $D_T(z,v)$ for every $z,v$, even for histories of different lengths.

## 6. The two limits

Define the nonnegative coordinates before step $t$ by

$$
U_t=\sum_{\ell<t}\lambda_\ell\bar u_\ell,\qquad
V_t=\sum_{\ell<t}\lambda_\ell(1-\bar u_\ell).
$$

As $z\to-\infty$, $z_t=z+U_t+o(1)$. As $z\to+\infty$, $z_t=z-V_t+o(1)$. In both cases $D_t\to0$ for every fixed step. Applying the recursion finitely many times yields

$$
\lim_{z\to-\infty} -e^{-z}D_T=\sum_t\lambda_t e^{U_t}\bar\phi_t,
\qquad
\lim_{z\to+\infty} -e^zD_T=\sum_t\lambda_t e^{V_t}\bar\phi_t.
$$

The functions $v\mapsto e^{v^\top\psi_i}$ are linearly independent. Restrict to a line with distinct projected coordinates and compare the largest exponential first. Thus identical responses imply equality, separately for every $i$, of both sums

$$
\sum_t\lambda_t\mu_{ti} e^{U_t},\qquad
\sum_t\lambda_t\mu_{ti} e^{V_t}.
$$

All exponents and coefficients are algebraic. Group equal exponents and apply [Lindemann–Weierstrass](https://arxiv.org/abs/2306.14352), which gives linear independence over the algebraic numbers of the exponentials of distinct algebraic numbers. For rational rates and frequencies, clearing the denominators of the exponents reduces this step to the transcendence of $e$. Hence both marginal measures of

$$
\nu_i=\sum_t\lambda_t\mu_{ti}\,\delta_{(U_t,V_t)}
$$

agree across histories. Here $\delta_{(u,v)}$ denotes point mass.

## 7. Why the marginals determine time

Both coordinates are nondecreasing. Along a history the conditions $U_t\le a$ and $V_t\le b$ each select an initial segment. Their intersection is the shorter segment, including in the presence of ties. The mass of a lower rectangle under $\nu_i$ is therefore the **minimum** of its two marginal cumulative masses. This determines $\nu_i$ completely.

Summing the coordinates maps each atom to $\sum_{\ell<t}\lambda_\ell$, strictly increasing with $t$. At each such time, total mass over examples is $\lambda_t>0$, and the individual masses divided by that total are precisely $\mu_{ti}$. The rates follow by dividing by $2(1+mc^2)$. The empty history has no mass. The two histories must be equal, completing the proof.

## 8. An elementary one-pass variant

For a single pass in which each included example occurs once, fix a common positive real learning rate and a common nonincreasing sequence of batch sizes $b_t$. The rate may even be transcendental. The two sums in Section 6 vanish for an absent example. For a present example their product is

$$
\lambda^2 e^{\lambda t}/b_t^2,
$$

where $t$ is its unique step and $\lambda=2(1+mc^2)\eta$. This is strictly increasing with $t$. Equality of both sums forces equality of every batch directly, without any transcendence theorem. The same analytic zero-set argument applies to the finite family for that fixed rate and shape.

## 9. Boundaries of the statement

- The quantifiers fix the catalogue and probe first. The proof uses a full-dimensional initialization density, including biases. Common deterministic zero biases are outside that sufficient condition.
- For ReLU, an open set of initializations can keep the entire last hidden layer strictly inactive on every input and the probe. Two different examples of the same class then give identical one-step predictions. The analytic conclusion does not extend to every activation.
- A real rate selected after seeing the initialization raises a [different quantifier](restarts.md). The separate [real-coefficient proof](real-histories.md) covers two momentum conventions. Neither argument addresses weight decay, batch normalization or dropout.
- For infinitely many histories in a bounded score interval, a uniform positive separation is impossible. A finite-precision observation can identify far less. A proof of uniqueness supplies neither an efficient test nor evidence that a claimed run actually occurred.
