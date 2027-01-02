# A predictor acquires a delayed change of control

At training update 1,232 a predictor can run forever without recovering a minority report. At update 1,233 the same pair of initial readings makes the report win on both channels after eighteen autonomous steps. The training loss follows a geometric curve through that boundary.

The learner fits all four entries of a matrix from zero by predicting the next pair of scalar readings. It never sees a token, a recovery trial, a target for an autonomous rollout or an instruction to reverse a decision. A two-channel sensor, a linear predictor and the decision to feed its predictions back are design choices. We derive which feedback coefficients are learned and exactly when they change what will win.

This note concerns a minimal model. The real-valued results do not depend on a language model checkpoint. [modes.py](modes.py) uses standard-library integer and rational arithmetic. The [record](modes.txt) includes a separate fit to a finite stream.

## 1. Training on observations alone

Fix $1/2<a<1$, $0<r<1$, $1/2<d<1$. A stationary scalar source $Y_t$ has mean zero, finite positive variance and conditional expectation $rY_t$ for its next value given its history. Its stationary hidden sensor state obeys

$$
X_t=aX_{t-1}+(1-a)Y_t.
$$

The sensor emits two simultaneous readings, fast $U$ and slow $V$,

$$
U_t=[1-d(1-a)]X_{t-1}+d(1-a)Y_t,
$$

$$
V_t=[1-(1-d)(1-a)]X_{t-1}+(1-d)(1-a)Y_t.
$$

Only $Z_t=(U_t,V_t)^\top$ is observed. In particular neither reading is the old state or the new input. The pair retains an invertible linear contrast. There is information to recover. When $d=1/2$ the two channels coincide and that contrast vanishes.

Starting with $W_0=0$, train a real $2\times2$ matrix with

$$
\mathcal L(W)=\tfrac12\mathbb E\|Z_{t+1}-WZ_t\|^2,
\qquad W_{k+1}=W_k+\eta(B-W_k\Sigma),
$$

where $\Sigma=\mathbb E[Z_tZ_t^\top]$, $B=\mathbb E[Z_{t+1}Z_t^\top]$, and $\eta=1/\lambda_{\max}(\Sigma)$. These are moments of observations. The source and sensor parameters enter the proof. The training algorithm can operate on $B,\Sigma$ alone. The integer $k$ counts population gradient updates. It does not count examples.

## 2. Solving the learning dynamics

For analysis put

$$
S=\begin{pmatrix}d&1-d\\1-d&d\end{pmatrix},
\qquad A=\begin{pmatrix}a+r&-ar\\1&0\end{pmatrix}.
$$

Then $Z_t=S(X_t,X_{t-1})^\top$. Substitution gives

$$
X_{t+1}=(a+r)X_t-arX_{t-1}+(1-a)(Y_{t+1}-rY_t).
$$

The residual has conditional mean zero. The first lag correlation of $X$ is $c=(a+r)/(1+ar)$, by multiplying this equation by $X_t$ and using stationarity. As $S$ is invertible and $c<1$, the observation covariance is positive definite. The unique optimum is $W_*=B\Sigma^{-1}=SAS^{-1}$.

The covariance has eigenvectors $(1,1)^\top$ and $(1,-1)^\top$ with eigenvalues $\operatorname{Var}(X)(1+c)$ and $\operatorname{Var}(X)(2d-1)^2(1-c)$ respectively. Let $P_-$ project orthogonally onto the difference direction. Define

$$
\beta=1-(2d-1)^2\frac{(1-a)(1-r)}{(1+a)(1+r)},\qquad \delta=\beta^k.
$$

Since $I-\eta\Sigma=\beta P_-$ and $S$ commutes with $P_-$, at every $k\ge1$

$$
W_k=W_*(I-\delta P_-)=S A_k S^{-1},
\qquad
A_k=\begin{pmatrix}
 a+r-q\delta/2 & -ar+q\delta/2\\
 1-\delta/2 & \delta/2
\end{pmatrix},\quad q=a+r+ar.
$$

The difference mode grows into the fit more slowly than the common mode. The loss is quadratic so

$$
\mathcal L(W_k)-\mathcal L(W_*)=
\tfrac12\lambda_{\min}(\Sigma)\|W_*P_-\|_F^2\,\beta^{2k}.
$$

The fraction of the remaining excess loss removed by an update is the same at every $k\ge1$.

## 3. A threshold without a training target for recall

Freeze $W_k$. Apply it across coordinates of any finite new alphabet. The rows of the initial state $D_0$ are the two simultaneous readings with old input $e_z$ and last report $e_F$, $F\ne z$,

$$
D_0=S\begin{pmatrix}a e_z^\top+(1-a)e_F^\top\\ e_z^\top\end{pmatrix},
\qquad D_{n+1}=W_kD_n .
$$

Here $n$ counts free steps. Only the two rows of $D_0$ survive. They both favour $z$. The update has no further input and the readout in each row is simply its largest coordinate. The scores need not be probabilities. Copying the scalar predictor over coordinates imposes a shared rule and requires no knowledge of the alphabet during training.

**Theorem.** Set $s=2a-1$. At any finite $k\ge1$ both channels eventually select $F$ permanently if and only if

$$
                 (q-s)\beta^k<r-s .
$$

If the inequality fails, $z$ remains first on both rows at every finite free step. In particular increasing the number of training updates cannot help when $r\le s$.

**Proof.** Write $\chi$ for the characteristic polynomial of $A_k$. Its determinant is $ar(1-\delta)>0$. We have

$$
\chi(a)=-\tfrac12\delta a(1-a)(1+r)<0,
\qquad
\chi(1)=(1-a)(1-r)(1-\delta/2)>0.
$$

There are distinct real roots $0<\lambda_-<a<\lambda_+<1$. In the latent coordinates corresponding to $S^{-1}$ the eigenvectors are $(\ell_\pm,1)^\top$ with

$$
\ell_\pm=\frac{\lambda_\pm-\delta/2}{1-\delta/2}.
$$

Since $\lambda_+>a>1/2$, the leading eigenvector has two positive entries, also after multiplication by $S$.

The latent initial margin of $F$ over $z$ is $(-s,-1)^\top$. Its coefficient on the leading eigenvector is $(\ell_- -s)/(\ell_+-\ell_-)$. For each observed row the margin divided by $\lambda_+^n$ interpolates monotonically between its negative starting value and the leading coefficient times a positive entry. This follows by writing the normalized margin as a constant plus a multiple of $(\lambda_-/\lambda_+)^n$. Thus a strict eventual lead is equivalent to $\ell_->s$. Equality leaves a strict deficit at every finite step. Against every other token the latent margin starts at $(1-a,0)^\top$. It has a positive leading coefficient and both observed initial margins are positive, so it remains positive.

Finally put $h=s+\delta(1-s)/2<a$. The condition $\ell_->s$ means $\lambda_->h$, equivalently $\chi(h)>0$, since $h<\lambda_+$. Direct substitution gives

$$
\chi(h)=(1-\delta/2)\frac{1-s}{2}\big[(r-s)-(q-s)\delta\big].
$$

All prefactors are positive, proving the threshold.

## 4. Learning time and autonomous time are different

For $r>s$ the first successful training update is

$$
k_*=1+\left\lfloor
\frac{\log((q-s)/(r-s))}{-\log\beta}
\right\rfloor.
$$

The strict inequality matters when the quotient is an integer. As $d$ approaches $1/2$, $k_*$ diverges in proportion to $(2d-1)^{-2}$. At $d=1/2$ zero initialization and equal readings give identical rows with nonnegative scalar dynamics on that line. No reversal occurs. For fixed $a,d$, the count diverges both as $r$ decreases to $s$ and as $r$ increases to one. In the latter limit the covariance in the difference direction vanishes relative to that in the common direction.

Take $a=4/5$, $r=9/10$, $d=3/4$. The learner sees initial mixtures $0.85e_z+0.15e_F$ and $0.95e_z+0.05e_F$. Its threshold is

$$
(683/684)^k < 15/91.
$$

The exact integer comparison first holds at $k=1233$. The least-squares limit is

$$
W_*=\begin{pmatrix}2.5575&-1.5725\\1.8525&-0.8575\end{pmatrix}.
$$

| Population updates | First permanent lead on fast row | First permanent lead on slow row |
| ---: | ---: | ---: |
| 1,232 | Never | Never |
| 1,233 | 18 | 18 |
| 1,234 | 16 | 16 |
| 1,333 | 7 | 7 |
| Optimum | 3 | 4 |

Both matrices at 1,232 and 1,233 already have negative second columns. The mere appearance of inhibition does not suffice. The learned coefficients must produce a positive projection of the minority report's margin onto the slower-decaying mode.

A matrix with all entries nonnegative cannot reverse two strict rowwise preferences for the same token. Multiplying nonnegative margins by such a matrix preserves nonnegativity. A one-channel linear predictor fitted to this positively correlated scalar process also preserves the initial order.

## 5. Arbitrary initial mixtures and exact signs

The same test works for any initial two-row score table, even when it did not come from the training sensor. For a candidate $F$ and rival $v$, put $b=D_0[:,F]-D_0[:,v]$. For any real two-by-two matrix $W$ with positive distinct roots $\lambda_+>\lambda_-$,

$$
\frac{W^n b}{\lambda_+^n}=g+
(\lambda_-/\lambda_+)^n(b-g),
\qquad g=\frac{Wb-\lambda_-b}{\lambda_+-\lambda_-}.
$$

A row $i$ eventually favours $F$ strictly over $v$ forever precisely if $g_i>0$, or $g_i=0$ and $b_i>0$. Check every competitor. If $b_i<0<g_i$, the first strict crossing is the first integer $n$ with

$$
 n>\frac{\log((g_i-b_i)/g_i)}{\log(\lambda_+/\lambda_-)}.
$$

For the displayed optimum, changing the old shares to $0.70,0.90$ still restores the report. At $0.90,0.91$ both channels keep the installed token forever. Thus observing two mixtures does not by itself guarantee retrieval.

With roots below one all scores decay toward zero. Permanent preference means an ordering in exact arithmetic. A common positive normalization of the whole two-row state at every update preserves the entire sequence of winners by linear homogeneity. Away from the boundary this can keep the limiting directional margin nonzero. This is an optional additional operation. The reported checks use exact comparisons, with positive common denominators cleared, and make no finite-precision guarantee.

## 6. A separate finite-stream fit

The script also generates a single scalar sign stream. A flip occurs with probability $1/20$ at each step. The random generator uses seed 179. The hidden blur is rounded to the nearest billionth. After discarding 256 transitions the script fits all four entries by empirical least squares on 20,000 pairs of simultaneous observations. Neither the sign stream nor the hidden blur is supplied to the regression.

The resulting matrix is approximately

$$
\begin{pmatrix}
2.552909&-1.567664\\
1.850970&-0.855888
\end{pmatrix}.
$$

The initial mixtures used above give permanent switches at steps three and four. The arithmetic uses exact sample moments and exact signs for the two eigenmodes. This is one reproducible finite sample. Its least-squares check is separate from the population gradient count.

Run `python3 -I -B modes.py` from this directory. The script compares a direct matrix gradient iteration based on the lagged observation covariance with the mode formula at selected training steps. It checks dominant projections via integer comparisons against a discriminant, then finds the first strict leads by propagating integer numerators. Floating point is used only to print the empirical coefficients.
