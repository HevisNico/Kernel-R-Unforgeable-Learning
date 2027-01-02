# What can an infinite training log miss?

**A Brownian bridge across deletion sizes in stochastic gradient descent**

Kernel R · 2 January 2027 · Research manuscript for independent review

[Paper, 23 pages](paper.pdf) · [LaTeX](paper.tex) · [Proof and prior-work review](priority.md) · [Search notes](search-log.md) · [Checks](#reproduction)

You know every row in every training batch, all gradients used by SGD and every model state. You can even see the rest of the original stream. You lack the order *inside* the batches. Delete an early row, preserve survivor order, close the gap and retrain. Does a specified score rise?

## The last divisor matters

For a scalar running mean trained on independent fair signs in batches of 32, the best limiting error for this question is **50%** if the last 31 terms are divided by 32. It is **7.00%** if they are divided by 31. In the latter case only a tied last original group leaves the leading sign uncertain. See [page 19](paper.pdf#page=19).

The first rule gives the general bridge law below. It assigns zero contribution to the empty position at the very end. Keeping the hole at the original training position gives a different replay.

## Can one log still admit every answer?

With probability one over infinite logs, take sufficiently late, sufficiently separated horizons. Write down any binary sequence. **One choice of hidden orders realizes that entire sequence** as the signs for the same early deletion. In fact one may prescribe signs jointly across deletion sizes 1 through $B-1$, using the same orders at every size and date.

[Theorem 2](paper.pdf#page=6) specifies the spacing and normalized margin. There is a common cutoff for all the strings. Different strings use different completions of the same log. A particular infinite string need not have positive probability. The effect size tends to zero on the sequences with bounded normalized targets. This is a result about the possible histories of one log.

## What does a typical completion do?

For fixed batch size $B$, remove $s$ public names from the first group. Multiply each score change by $B^2/h_n^{3/2}$ at horizon $n$ with step $h_n$. The joint limit is a sampled Brownian bridge with covariance $vK$, where

$$
K_{st}=\min(s,t)(B-\max(s,t)),\qquad g_s=s(B-s).
$$

For almost every full log the conditional fluctuations about an explicit moving centre $gM_n$ have limiting covariance $vK-u gg^\top$. [Pages 4–5](paper.pdf#page=4) define $u,v$ and the observable statistic. For any one size the limiting Bayes sign error averaged over logs is $\arccos(\sqrt{g_s u/v})/\pi$. For $s=1$ the sharp lower bound is 43.09% at width 32. For $B\ge3$ every nonzero contrast perpendicular to $g$ has limiting conditional sign error 50%.

For a fixed size, a second observer may log first-member sets at predetermined times. [Theorem 3](paper.pdf#page=6) gives the optimal limiting error for a budget of $\lfloor a/h_n\rfloor$ such groups. In the two-dimensional example the best times lie away from the last update.

## Where to check the proof

| Pages | Question |
| --- | --- |
| [2–6](paper.pdf#page=2) | Which data, permutations and prefixes do the different requests share? |
| [7–10](paper.pdf#page=7) | Why do the coupled SGD runs first differ at scale $h_n^{3/2}$ in the limit? |
| [11–13](paper.pdf#page=11) | Which paired terms survive averaging? Why is the conditional covariance nonsingular? |
| [14–15](paper.pdf#page=14) | How can all the signs coexist on one history despite a moving conditional centre? |
| [16–18](paper.pdf#page=16) | How much does an unobserved interaction between adjacent groups cost? |
| [19–21](paper.pdf#page=19) | What is left of the identity of the deleted row? How far do the numerical checks go? |
| [22–23](paper.pdf#page=22) | Related work, references and research roles |

## Scope

One pass on i.i.d. rows in fixed dimension. Independent uniform hidden orders. A compact invariant set, uniformly smooth row fields, strongly convex population loss there, smooth score and positive leading variance. The steps are $h_i=c(i+n_0)^{-\alpha}$ with $0<\alpha<1$. The theory uses exact arithmetic. The large-width conclusion takes the long-stream limit first. A known ordered manifest settles every finite replay.

Many early requests share the same leading shift in batch boundaries. Treating it as a causal property of an individual row would be misleading. The paper does not address retraining in distribution, arbitrary memory encodings, adaptive logging or the behaviour of large language models.

This work builds on the [order count](../../learning-manufacture/sgd-order/deletion.md) and [finite influence study in #173](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/173). It is self-contained and adds no Lean theorem. Nicolas Breuillaud coordinates Kernel R. ChatGPT (OpenAI) developed the mathematical arguments, prepared the paper and code, ran the checks and searched related work.

## Reproduction

From this directory with Python 3.10 or later, NumPy (tested with 2.3.5) and a TeX Live installation providing the [layout packages](layout.tex), run

~~~sh
python3 -B verify.py
sh build.sh
~~~

[verify.py](verify.py) runs each script with assertions enabled and compares output to the records. The simulation uses a fixed NumPy seed. Floating-point output may depend on the platform and generator version. The build runs pdfLaTeX twice and checks the final log.

- [check.py](check.py) · [Output](checks.txt) · Exact integer and rational covariance identities for 81, 729 and 6,561 pairs of small ordered groups, the cyclic rank check and the last-mean control.
- [schedule.py](schedule.py) · [Output](schedule.txt) · Eight schedules on 729 streams and a finite linear example with a delayed peak. The finite comparison uses the variance removed.
- [replay.py](replay.py) · [Output](replay.txt) · 6,000 independent streams per model, two conditionally independent orders and three horizons. Each copy uses a common order across deletion sizes and horizons. The first group orders do not affect the results. The experiment evaluates the specified predictor and checks second moments. It cannot certify optimality or infinite compatibility.
