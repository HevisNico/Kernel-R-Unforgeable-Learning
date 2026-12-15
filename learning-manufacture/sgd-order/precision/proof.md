# A sharp resolution bound for one deletion

[Statement and checks](README.md) · [Data generator](fixture.py) · [Order memory](../deletion.md)

## 1. A family with a common training trajectory

Fix an integer $n\ge4$. Write

$$
N=2^n,\quad k=\lceil\log_2(256n)\rceil,\quad L=2^k,\quad
\epsilon=1/L,\quad 0\le m\le k-2.
$$

Here $m$ is an integer. In particular $\epsilon\le1/1024$ and $n\epsilon\le1/256$.
Use binary logistic regression without an intercept, one scalar parameter and loss
$\log(1+\exp(-uw))$ for signed feature $u=yx$, where $x>0$ and $y=\pm1$.
A mean gradient step of size 2 on two rows gives

$$
g(u,w)=\frac{u}{1+\exp(uw)},\qquad
F_{u,v}(w)=w+g(u,w)+g(v,w).
$$

For a singleton use $F_{u,u}$. The final score is $P(w)=\sigma(5w)$, where $\sigma$ is the logistic sigmoid. Every run starts in $[-1,1]$. Only the final bin $\lfloor 2^b P(w)\rfloor$ is observed. A restart can change the initial parameter, including in response to earlier observations. The data, word, training rule, deletion, probe and quantizer remain fixed.

Define signed rows

$$
U_{j,s}=(-1)^j(1+2\epsilon+i_{j,s}\epsilon^3)+s\epsilon,
\qquad
i_{0,0}=1,\quad i_{j,+1}=2j,\quad i_{j,-1}=2j+1,\quad i_{n+1,0}=2n+2.
$$

Take $s_0=s_{n+1}=0$. The $n$ variable signs $s_1,\ldots,s_n$ specify the order. The original flat stream, read in pairs from the left, consists of the following rows in sequence.

1. For $j=1,\ldots,8k$, append $(1+(2j-1)\epsilon^4,-(1+2j\epsilon^4))$.
2. Append $(-3/4,U_{0,0})$.
3. For $j=1,\ldots,n$, append $(U_{j,s_j},U_{j,-s_j})$.
4. Append the single row $U_{n+1,0}$.
5. For $\ell=1,\ldots,m$, append $(2(D+2\ell-1)\epsilon^4,-2(D+2\ell)\epsilon^4)$ with $D=\lfloor\sqrt{6}L^4/2\rfloor$.

The original final batch is a singleton. All $2n+16k+2m+3$ input magnitudes are distinct dyadics in $[3/4,5/2]$ with denominator dividing $L^4$. Indeed, the first block lies below $1+\epsilon$, the $U$ rows occupy three bands based at $1+\epsilon,1+2\epsilon,1+3\epsilon$ with distinct offsets at most $(2n+2)\epsilon^3\le\epsilon^2/64$, and the last block is within $4k\epsilon^4\le\epsilon^2/512$ of $\sqrt6$. The inequality for $k$ follows at $k=10$ and improves as $k$ grows. Thus each row takes $O(\log n)$ bits. The catalogue is independent of the word.

All original mean updates coincide step by step for a common start. Keeping the original batch boundaries after deleting $-3/4$ also makes every update independent of the word. These statements hold in exact arithmetic and with a deterministic rounding applied to the complete symmetric update.

**Compact replay.** Remove $-3/4$, keep the order of every survivor and regroup in pairs. Following the first $8k$ steps, the next $n+1$ pairs are exactly

$$
(U_{j-1,-s_{j-1}},U_{j,s_j}),\qquad 1\le j\le n+1.
$$

Call these the core. Call the state immediately after them the cut. The remaining $m$ pairs are now aligned. We call them gain steps because their derivatives have magnitude close to 2 on the relevant interval.

## 2. Separation at the cut

The derivative is

$$
F'_{u,v}(w)=1-\tfrac14\sum_{d\in(u,v)}d^2\operatorname{sech}^2(dw/2).
$$

We use $\operatorname{sech}^2 z=1-\tanh^2 z\ge1-z^2$. On $[-1,1]$ the first $8k$ maps and the core maps have derivative in $(0,2/3)$, since $1\le |d|\le1+4\epsilon$. They preserve this interval since $|F(0)|\le2\epsilon$. In the first block $F(0)=-\epsilon^4/2$. Consequently the core starts with

$$
|w|\le(2/3)^{8k}+3\epsilon^4/2\le3\epsilon^4
$$

using $(2/3)^8<1/16$.

Scale the state by $t=w/\epsilon$. For comparison only, start the core at zero and drop all $i_{j,s}\epsilon^3$ offsets. The resulting trajectory satisfies

$$
t_j=f_j(t_{j-1})+(s_j-s_{j-1})/2,\qquad f_j(0)=0.
$$

This follows by writing $g(u,w)=u(1-\tanh(uw/2))/2$. Each $f_j$ is odd and may depend on both signs of that step. On $|t|\le2$ the derivatives of both the comparison and actual scaled maps lie between

$$
p=\tfrac12-5\epsilon,\qquad q=\tfrac12-\epsilon/2.
$$

Indeed $1+\epsilon\le |d|\le1+4\epsilon$ and $\operatorname{sech}^2(dw/2)\ge1-(1+4\epsilon)^2\epsilon^2$. Also $|\partial g/\partial u|\le 1+|uw|/4\le2$ there. Restoring the two offsets changes a scaled update by at most $\epsilon/16$.

For $1\le j\le n$ the comparison state has sign $s_j$ and

$$
d_j\le |t_j|\le 1-d_j,\qquad d_j=p^{j-1}/2.
$$

The first state is $s_1/2$. Repeating a sign multiplies the magnitude by a factor in $[p,q]$. Switching signs gives one minus such a product. These two cases prove the interval by induction. At the final core step $|t_{n+1}|\le1/2$ because the last increment is $-s_n/2$. The actual scaled trajectory stays within $\epsilon/4$ of the comparison at every step. The initial difference is at most $3\epsilon^3$, and $q\epsilon/4+\epsilon/16<\epsilon/4$. This also verifies the domain used in the derivative estimates. Every exact cut state has magnitude below $.501\epsilon$.

Take two different words and let $h$ be their **last** differing sign. At step $h+1$ the new sign is common, including when it is zero. The two comparison increments differ by one. The distance at this step is at least

$$
1-2q(1-d_h)=\epsilon+2qd_h\ge\epsilon+p^h.
$$

Restoring both perturbations costs at most $\epsilon/2$ in total, even for different starts. The remaining $n-h$ maps are identical for the two words. Applying their lower derivative bound gives the exact cut separation

$$
|\Delta w_{\rm cut}|\ge\epsilon p^n
=\frac{\epsilon}{N}(1-10\epsilon)^n
\ge .95\,\frac{\epsilon}{N}.
$$

The comparison error is paid at the last differing pair. Paying it after the common tail would lose the exponential scale.

## 3. Propagation and precision of the state

Put $A=2+\epsilon^2$. Every gain step has $|F(0)|=\epsilon^4$ and $|F'|\le A$ globally. On $|w|\le.255$ its derivative is negative and

$$
|F'(w)|\ge2-5w^2-\epsilon^2 .
$$

Indeed each magnitude differs from $\sqrt6$ by at most $\epsilon^2/512$, so $\sum d^2/4$ is within $\epsilon^2$ of 3 and $\sum d^4/16<5$. For $\ell\le m$ we have

$$
A^\ell\le 2^\ell/(1-k\epsilon^2/2)<1.002\cdot 2^\ell,\qquad
|w_\ell|\le(.501\epsilon+\epsilon^4)A^\ell\le .51\cdot 2^\ell\epsilon,
$$

where $w_0$ here denotes the cut state. This holds throughout the interval of cut states. Using $\sum_{\ell=0}^{m-1}4^\ell\epsilon^2<1/48$, the product of derivative magnitudes lies between

$$
2^m\left(1-\frac{5(.51)^2}{2\cdot48}-k\epsilon^2/2\right)>.985\cdot2^m
\quad\text{and}\quad 1.002\cdot2^m .
$$

For the lower bound we used $\prod(1-a_i)\ge1-\sum a_i$ for $0\le a_i\le1$. The last magnitude is at most $.51/4$. Thus $P'(w)=(5/4)\operatorname{sech}^2(5w/2)$ lies between $(5/4)(1-(5\cdot.51/8)^2)$ and $5/4$ there.

Define the candidate bit threshold $b_{\star}=n+k-m$ and the scale $R=2^{b_{\star}-2}=N/(4\epsilon 2^m)$. All distinct words, over all starts, have exact probability separation greater than

$$
\frac{.95\cdot.985\cdot(5/4)(1-(5\cdot.51/8)^2)}{4R}
>\frac{.26}{R}.
$$

**Perturbed training.** Allow an arbitrary additive state error after *each* pair update in compact replay, of magnitude at most

$$
\tau=\frac{\epsilon}{1024N}.
$$

The first block and core remain in $[-1,1]$ by the bounds in Section 2. Their deviations from the same exact run are at most $3\tau$. Through the next $m$ maps the deviation is at most $A^m(3\tau+\tau/(A-1))\le8\cdot2^m\tau$. Using the global upper bound $5/4$ on the score derivative, each final probability changes by at most $10\cdot2^m\tau$. The two changes together cost less than $.005/R$.

For each word the image of the start and error box under the final score is a closed interval by continuity. The intervals for distinct words are separated by more than $1/(4R)=2^{-b_{\star}}$. In particular the same bin at $b_{\star}$ bits cannot occur for two words, even with different initializations and different allowed errors. One score suffices.

## 4. Why restarts cannot replace the last bit

Partition the words into groups of eight by fixing $s_4,\ldots,s_n$. Consider the first four core steps of the comparison from Section 2. Replacing $f_j(t)$ by $t/2$ gives the fourth state

$$
z_4=s_4/2-s_3/4-s_2/8-s_1/16 .
$$

These eight values have spacing $1/8$. The first step is exact in this linear comparison. Each of the next three steps contributes at most $5\epsilon$ of new error since $|t_j|\le1$ for $j\le4$. Hence at step four the comparison differs from $z_4$ by at most $5\epsilon(1+1/2+1/4)$. Including the row offsets and initial state, each exact scaled state is within $9\epsilon$ of its corresponding $z_4$.

The order is therefore strict. The remaining $n-3$ core maps are shared within the group and have slopes below $1/2$. The gain maps preserve or reverse the whole order. Including the allowed state errors cannot exchange two score intervals by Section 3. Number the eight intervals in increasing score order. For any points in intervals $r$ positions apart, the absolute score difference is bounded above by

$$
\frac54\cdot1.002\cdot 2^m\cdot
\epsilon\, 2^{-(n-3)}(r/8+18\epsilon)+\frac{.005}{R}
=\frac{(5/16)\cdot1.002(r+144\epsilon)+.005}{R}.
$$

With $\epsilon\le1/1024$ this is less than $1/R$ for $r=3$ and less than $3/R$ for $r=7$. Intervals two positions apart have separation greater than $1/(2R)$ by Section 3.

At $b_{\star}-1$ bits the bin width is $H=1/(2R)$. There are two possibilities for a group.

- If every interval gives just one bin, the group spans less than $6H$ and uses at most seven bins. Two words always agree.
- Otherwise some interval contains a grid threshold $z$. On at least one side it has three or more neighbors. On that side the second and third intervals lie entirely at distances strictly between $H$ and $2H$ from $z$. Thus both give the same single bin.

In either case there is a **fixed pair of words per group** that agree for every start and every allowed error sequence. This also works for a fixed translation of the grid. For the stated floor quantizer, all lower bit depths are coarsenings. No adaptive choice of starts can separate such a pair. With a uniform word, even a randomized procedure has success probability at most $7/8$ at these depths. Condition on the procedure's independent randomness and use the indistinguishable pair in each group.

## 5. What can another suffix or quantizer achieve?

**Other fixed suffixes.** Keep the same compact training through the cut. Allow any fixed function of the cut alone with Lipschitz constant at most $(5/4)A^m$ as the final probability. This includes any $m$ fixed logistic steps with $u^2+v^2\le12+4\epsilon^2$ per step followed by the same probe, by the derivative formula. It also includes the constructed suffix. The comparison allows changes to the common suffix data, without any dependence on the word or restart.

All exact cut states lie in a range of length at most $1.002\epsilon$. At $b_{\star}-1$ bits the entire image meets at most

$$
2+2^{b_{\star}-1}(5/4)A^m\cdot 1.002\epsilon
\le 2+(5/8)(1.002)^2 N < N
$$

bins. Thus the proposed suffix attains the best possible **one-read** bit threshold in this class. For a guarantee against every allowed state perturbation, this lower bound also holds with unlimited restarts. Indeed, the exact cut states of any single word vary over starts by at most

$$
2(2/3)^{8k}2^{-(n+1)}\le \epsilon^4/N < \tau .
$$

An allowed error at the cut alone can make every restart of that word agree with its cut state for start zero. Then the fixed suffix yields just one possible answer per word under this choice of errors, and the same bin count applies. This last argument requires robustness to errors. Section 4 also covers error-free restarts for the specified suffix.

**Arbitrary fixed interval quantizer.** With $K$ consecutive cells at most $K-1$ of the disjoint score intervals from Section 3 can straddle cell boundaries. Every other word gives a constant response. For a deterministic procedure the number of different response behaviors over words is at most $K+(K-1)$ if each word has a fixed response function of the start. Equivalently, if $K\le N/2$, two of the constant words must agree, even allowing errors that vary between runs. This precludes zero-error identification with $n-1$ bits. Conversely, placing a threshold in each gap between adjacent intervals gives $N$ cells and exact identification with $n$ bits. The description length of that quantizer is excluded.

**Information at coarser resolution.** For a fixed start, a bin at depth $b$ can meet at most $\lceil 2^{b_{\star}-b}\rceil$ word intervals by their strict separation. For a uniform word $S$ and observed bin $Y$, this gives

$$
I(S\,;Y)\ge\max(0,n-\max(0,b_{\star}-b)).
$$

In fact the conditional entropy given each bin is at most the logarithm of its list size. With all $k-2$ gain steps the lower bound is $\min(n,\max(0,b-2))$ bits, within two bits of the counting upper bound $\min(n,b)$ at every depth.

## 6. State storage and readout precision differ

A nearest fixed-point rounding to $f=n+k+9$ fractional bits after every exact pair update has error at most $\tau$. The proof assumes enough integer range, exact inputs and a final floor applied directly to the score. It does not bound the intermediate precision needed to evaluate a gradient, sigmoid or bin boundary.

For the converse, suppose only the scalar rounded state is carried across the cut, with a deterministic common suffix and no overflow. Fix a start. For $f\ge1$ put $\delta=2^{-f}$. The first block and core keep the rounded trajectory in $[-1,1]$ since $2/3+2\epsilon+\delta/2<1$. The cut deviation is at most $3\delta/2$ by contraction. The cut therefore has at most

$$
1+(1.002\epsilon+3\delta)/\delta
=4+1.002\epsilon\,2^f
$$

possible grid values. This is less than $N$ if $f\le n+k-1$. With $f=0$ the rounded trajectory stays in $\{-1,0,1\}$ after the first step. Thus one run requires at least $n+k$ fractional state bits in this model, even if the final score is read exactly.

For adversarial error the scale is necessary even across restarts. Sort the $N$ exact cut intervals over all starts. The sum of the spans from the left endpoint of each interval to the right endpoint of the next is at most twice the total range. Some adjacent pair has union span at most $2.004\epsilon/(N-1)<4\epsilon/N$. Errors of size $2\epsilon/N$ at the cut alone can move both words to the same midpoint for all starts. No fixed common suffix observing only the cut can separate them under those errors.

Finally, suppose a service must reproduce the specified compact replay bin at depth $b_{\star}$ for a fixed start and deterministic training, with the original batch sets and trajectory public. Under exact symmetric training or the specified nearest rounding this public information is independent of the order word. The $N$ distinguishable answers force at least $n$ extra bits of fixed-length order storage. Storing the word attains the bound. Only one specified deletion and one finite-precision score are required for this conclusion.

## 7. Why the exact hidden-layer result gives no uniform bit budget

Here we switch back to the [analytic softmax networks](../theorem.md#1-statement) with a fixed positive schedule and a fixed class and probe. Fix any finite depth $b$, any finite number of starts and any joint law for them with a density, chosen independently of the catalogue below. Even with **one** unknown swap among four rows, the probability of agreement in every rounded observation can be made arbitrarily close to one.

Use distinct inputs $a,b_0,c,c+\lambda v$ for fixed nonzero $v$ and sufficiently small positive $\lambda$. Give the last two the same label. The original pairs are $(a,b_0)$ and the last two in either order. Delete $a$ and compact. At $\lambda=0$ the two replay responses agree identically. That common response is real analytic and nonconstant in the initial parameters. Indeed, sending the initial output bias of the tested class to either infinity sends its final probability to 1 or 0, respectively. Over finitely many steps the increment of each output bias is bounded. All other parameters remain bounded along this variation by induction, since softmax residuals are bounded and the hidden activations and their derivatives are bounded on bounded sets.

Thus the event that any of the finitely many limiting scores lands on a grid boundary has probability zero by the analytic zero-set theorem. Away from this event, continuity in the training inputs gives identical bins in every experiment for all sufficiently small $\lambda$. Bounded convergence proves the assertion. The same proof works for a fixed finite adaptive decision tree whose potential starts each have an absolutely continuous marginal law independent of $\lambda$, by taking the union over its nodes.

For each fixed sufficiently small $\lambda>0$ the surviving batch sequences are different. The [exact separation argument](../real-histories.md) therefore distinguishes them almost surely at full precision. This obstruction uses arbitrarily close inputs. It leaves open quantitative bounds for restricted catalogues with a prescribed minimum spacing and controlled dynamics.
