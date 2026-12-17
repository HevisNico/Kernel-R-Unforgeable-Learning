# Priority review for *How rare is a reliable record?*

17 December 2026 · [Manuscript](eligibility.pdf) · [LaTeX](eligibility.tex) · [Independent program](check_eligibility.py) · [Results](eligibility.txt)

## Finding

There is a direct precedent for the rate function. **Igal Sason obtained the same transform, the same optimizing parameter and the same three-point law** in a concentration problem with conditional symmetry. See [the author's 2013 version](https://webee.technion.ac.il/people/sason/SPL_2013_Martingales.pdf), Theorem 1, Corollary 4, equations (25), (29) and (30), and the proof after (31). The parameter correspondence is given below. The centered calculation in the present manuscript is a short consequence of this moment comparison and the entropy variational inequality.

The most relevant question for priority is whether the same value has been proved optimal **over biased reference scores** for two separate changes of law with a common reference. This search found no equivalent theorem with that optimization, the stated sufficient condition and the bias penalty. The result should be treated as a candidate contribution pending independent review. The absence of a match in the searches below does not establish precedence.

## What to compare

For $h\in[-1,1]$ put $a=\mu h$. The unknowns are a common reference law $\mu$, two alternative laws $\nu_\pm$, and a score $h$. Minimize the larger of $D(\nu_+\Vert\mu)$ and $D(\nu_-\Vert\mu)$ subject to

$$
\operatorname{Var}_\mu h\le v(1-a^2),
\qquad \nu_+h-\nu_-h\ge 2\delta.
$$

With $M_v(t)=1+v(\cosh t-1)$ and $t_*$ maximizing $t\delta-\ln M_v(t)$, the paper gives the exact answer $t_*\delta-\ln M_v(t_*)$ when $v(\sinh t_*-t_*)\ge1$. The argument imposes no symmetry on the law of $h$. The centered case holds for all separations. The paper leaves the general small-separation regime open.

| Part of the claim | Status and closest comparison |
| --- | --- |
| [Three-point transform, pp. 3–4](eligibility.pdf#page=3) | Prior formula in Sason. Put the jump bound equal to one, his normalized variance equal to $v$ and his normalized deviation equal to $\delta$. His three masses are $v/2,1-v,v/2$. |
| [Two weighted log moments, pp. 5–7](eligibility.pdf#page=5) | Principal proof to check. The sign-specific weights are $(1\mp a)/2$ and the tilt magnitudes are $t/(1\mp a)$. The proof compares the two moments together. It also bounds the additional cost of bias by at least $a^4/24$ at any admissible tilt. |
| [Equality and channel statement, p. 8](eligibility.pdf#page=8) | Opposite exponential tilting is standard. The channel formulation follows from the moment result and the definition of maximal correlation. The equality law has a binary output and a three-valued input. |
| [Selection, pp. 9–11](eligibility.pdf#page=9) | Bayes conditioning, a fixed-reference entropy contraction before the cut and variance contraction after it. The equality example at the cut does not prove equality in the full noisy chain. |
| [Hypercontractivity, pp. 12–13](eligibility.pdf#page=12) | The initial proposal and numerical target were communicated by Nicolas Breuillaud. The first bound is a direct application of classical tools. The refinements separate the signs and split one noise operator. We make no priority claim for the underlying techniques. |
| [Numerical comparison, pp. 14–15](eligibility.pdf#page=14) | A new calculation for the example in [the earlier memory manuscript, p. 22](records.pdf#page=22). The stated upper bounds are certified using rational arithmetic. |

### Why the symmetric theorem alone does not give the result

With an arbitrary reference mean, centering $h$ changes its range. A concrete obstruction occurs for $h=-1$ with probability $1/100$ and $h=2/3$ otherwise. Here $a=13/20$ and $v=1/21$. At $t=6$, the geometric mean of the positive and negative exponential moments exceeds 14, whereas $M_v(6)<11$. Subtracting a constant leaves their product unchanged. The program proves these comparisons with rational bounds. This rules out a direct application of the equal-tilt calculation to the asymmetric case. It does not rule out other routes to the theorem.

## Literature compared

### Exponential moments, entropy and decision theory

- [Sason, *Tightened exponential bounds for discrete-time conditionally symmetric martingales with bounded jumps* (2013)](https://arxiv.org/abs/1201.0533). Direct antecedent described above. His symmetric moment bound and asymptotically attaining martingale already contain the function optimized here. Our claim concerns a finite two-alternative optimization allowing an arbitrary reference mean.
- [Bennett, *Probability inequalities for the sum of independent random variables* (1962)](https://doi.org/10.1080/01621459.1962.10482149) and [Pinelis, *On the Bennett–Hoeffding inequality* (2014)](https://doi.org/10.1214/12-AIHP495). Prior methods for bounding exponential moments with one-sided or moment information. The remainder $(\exp(tz)-1-tz)/z^2$ is a classical tool. Our proof balances a positive and a negative deviation with different normalization lengths.
- [Dupuis, Katsoulakis, Pantazis and Plecháč, path-space information bounds](https://arxiv.org/abs/1503.05136). Variational bounds for expectations under changes of measure and their use in uncertainty quantification. The exponential tilt and entropy inequality on p. 4 are standard.
- [Nishiyama and Sason (2020), Theorem 2](https://www.mdpi.com/1099-4300/22/5/563). A sharp bound on one divergence given means and variances under two measures. Here the two changes of law share a reference and only the reference variance is constrained. Separate minimization for each alternative would allow different extremal references.
- [Levy, *Robust hypothesis testing with a relative entropy tolerance*](https://arxiv.org/abs/0707.2926). Studies minimax error with KL neighborhoods of nominal hypotheses. Our objective is the least common budget that permits separation. The direction of optimization and the role of the reference differ.

### Contraction and channel comparison

- [Witsenhausen (1975)](https://doi.org/10.1137/0128010), [Anantharam, Gohari, Kamath and Nair](https://arxiv.org/abs/1304.6133) and [Makur and Zheng](https://arxiv.org/abs/1510.01844) connect maximal correlation, hypercontractivity and contraction coefficients. A fixed-reference variance contraction cannot in general be substituted for a fixed-reference entropy contraction. Our intermediate testing bound uses these as two distinct inputs.
- [Raginsky](https://arxiv.org/abs/1411.3575) and [Polyanskiy and Wu](https://arxiv.org/abs/1508.06025) discuss contraction, tensorization and composition. [Polyanskiy and Wu on input constraints](https://arxiv.org/abs/1405.3629) develop nonlinear contraction curves. In the present optimization the budget controls each of two alternative input laws relative to the same reference.
- [Guo, *A Sharp Mutual Information Bound for Binary Pairs* (November 2026 preprint)](https://arxiv.org/abs/2611.02392). A close recent comparison by abstract and indexed text. The theorem concerns mutual information of a binary pair at a given distribution-dependent KL contraction coefficient. Our channel problem constrains squared maximal correlation and optimizes the variation distance of the outputs of two changes of input law.
- [Boczkowski, *Extended extremes of information combining*](https://arxiv.org/abs/1201.6046). Binary erasure distributions already occur as optimizers of moment problems in coding. The mere occurrence of a three-point law is not a contribution here.

### Binary noise, partial observations and common randomness

- [Bonami (1970)](https://numdam.org/item/AIF_1970__20_2_335_0/), [Beckner (1975)](https://www1.cmc.edu/pages/faculty/MONeill/Math%20138/papers138/Beckner.pdf) and [O'Donnell, Lecture 16, Theorem 1.1 and historical notes](https://www.cs.cmu.edu/~odonnell/boolean-analysis/lecture16.pdf). The condition for the two norms is $r^2\le(a-1)/(b-1)$. The kernel between noise steps is a contraction at each exponent because it preserves the uniform law.
- [Kamath and Anantharam, *On non-interactive simulation of joint distributions*](https://arxiv.org/abs/1505.00769). Hypercontractivity can improve impossibility results obtained by maximal correlation alone. Our selected-history experiment permits abstention on the earlier side, with a balance requirement among participating trials.
- [Wyner and Ziv (1973)](https://doi.org/10.1109/TIT.1973.1055107) give the binary entropy comparison behind the classical noise estimate. The power-series argument used here fixes the relevant coefficient and log units directly.
- The [companion paper](records.pdf) establishes the noise model, the spectral estimate, the conditional preparation argument and the baseline calculation. In the new paper each is stated and derived again so that the comparison can be checked independently.

## Search coverage and reproducibility

Public web and arXiv full-text searches were used, with follow-up examination of the relevant formulas in Sason, the binary noise theorem in O'Donnell and the objective in Nishiyama–Sason. Several peripheral comparisons rely on abstracts or indexed passages. No exhaustive review of subscription material, non-English sources or unpublished arguments was possible.

Representative combinations of terms used in the search included the following.

- Hypercontractivity, maximal correlation, small sets, non-interactive simulation, rare events, erasure, one-sided abort and agreement.
- Fixed-reference contraction, chi-squared divergence, KL balls, output variation, binary testing, relative entropy tolerance and input constraints.
- Bounded score, prescribed moments, extremal change of expectation, two distributions, Bennett, symmetric increments, hyperbolic cosine and three-point law.
- Conditional symmetry, asymmetric intervals, bounded martingale jumps, Sason, optimal exponent and variance.

The main residual search risk is an equivalent weighted log-moment inequality under a different parametrization in extremal probability, robust statistics or strong data processing. A reviewer can test priority by checking whether a source handles a freely biased common reference, both alternatives and the same normalized variance constraint in a single optimization.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
