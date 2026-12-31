# Small circuits and costly rejections

**Kernel R · 31 December 2026 · Research notes for independent review**

[Main paper, 21 pages](paper.pdf) · [LaTeX](paper.tex) · [What every membership circuit must do, 14 pages](circuits.pdf) · [LaTeX](circuits.tex) · [Layout](layout.tex)

[Proof and prior-work review](priority.md) · [Search log](search-log.md) · [Verification archive](verification.zip) · [Test guide](TESTS.md) · [Results](checks.txt)

Does requiring a correct answer on **every** port word make a large residual tensor cost a lower bound for Boolean circuit size? What part of that cube is essential for the exact question?

## The original hosts

For the membership question in [Spine.lean](../../learning-manufacture/lean/Spine.lean), start at [Theorem 5, pages 15–17](paper.pdf#page=15). It applies to every regular host of [One cut in a regular host](../one-cut/paper.pdf), including the one in [Two projections of the same memory test](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/170).

Write $N=182m$ for the number of ports on $m$ product lines and $V=3m/4$ for the number of group variables. Consider the promise $\Pi_k$ on this **same** host.

- All controls are present. The variables with four full cells form one connected set of more than $k$ variables. Other cells display singletons.
- Each line meets the set in zero, two or three variables. Lines missing the set display a prescribed satisfying triple.
- Every subset of at most $k$ remaining variables admits a filling of the equations internal to that subset.

Let $s$ be minimum circuit size on all words, $s_k$ minimum size on this promise. Write $R,R_k$ for the maximum cost of a rejection passing the local tests, on the full cube and on the promise respectively. For a universal $C$,

$$
s_k\le s\le V s_k + N^C2^{Ck},\qquad R_k\le R\le V+\max(60^k,R_k).
$$

For logarithmic $k$ each superpolynomial question survives the restriction. The two comparisons are separate. A bound on $R_k$ alone gives no such bound on $s_k$.

The entire promise has at most $2^V60^m$ words, compared with at least $3601^m$ accepted words. Two polynomial-size CNFs can enclose membership with arbitrarily small inverse-polynomial error relative to the number of accepted words, even with controls fixed. They disagree everywhere on $\Pi_k$. The upper CNF accepts every well-formed rejection of cost greater than $60^{k-1}$. See [pages 18–20](paper.pdf#page=18) for the counting argument and a stronger tail estimate valid simultaneously over all fields.

## A different host tests the proposed inference

[Theorem 1](paper.pdf#page=3) gives a simple 3-uniform, 4-regular $A_5$ family with expanding incidence graphs and a single-line repair. Its membership function has polynomial-size circuits on the entire cube. Over each fixed finite field,

$$
T_{\mathbb K}(\mathbf 1^N)=2^{\Theta_{\mathbb K}(\sqrt N)}.
$$

This is also the order of the maximum over all well-formed rejections. An equal-weight family of $60^{\Theta(N)}$ words gives an ordered group product test. Every rejection there has that cost and is two port changes from an acceptance.

In (1) each product consists of unary functions of the free physical variables. It must vanish whenever its assigned residual line holds. The restriction on each summand is essential.

| Pages | Main argument |
| --- | --- |
| [2–6](paper.pdf#page=2) | The local tests, two constant assemblies and the expanding host |
| [7–9](paper.pdf#page=7) | Planar reduction for every word, the ordered product and a uniform upper bound |
| [10–13](paper.pdf#page=10) | A source width bound, two copies of one defective flow and a common contraction |
| [14](paper.pdf#page=14) | The modular predicate of the earlier paper and group programs |
| [15–20](paper.pdf#page=15) | Exact restriction and frequency estimates on any regular host |

## General and restricted circuits

The [companion](circuits.pdf) applies to both examples. Every circuit needs at least $2N-1+\lceil29V/8\rceil$ binary AND and OR gates even with free complements. When the host is inconsistent and admits a single-line repair, the exact NOT count is $\lceil\log_2(m+V+1)\rceil$. A size-$s$ circuit can attain this count with size $O(s+N\log^2 N)$.

On expanding hosts, the uniform distribution on accepted words controls rectangles for every cut. This gives an exponential lower bound for decomposable negation normal forms even with errors. General circuits satisfy a condition on the overlap or the sensitivities of a gate and its contexts. Arbitrary sharing is allowed throughout the general bounds.

**Open question.** A superpolynomial lower bound for general circuits on the earlier host remains open. The new host excludes a polynomial comparison valid throughout the class, even with a circuit correct on every word. Its exponent leaves room for hypotheses requiring $2^{\Omega(N)}$ tensor cost.

## Reproduction

~~~sh
sh verify.sh
sh build.sh
python3 -B bundle.py
~~~

Nicolas Breuillaud coordinates Kernel R and proposed testing the lower bound on the whole cube. ChatGPT (OpenAI) developed the arguments and prepared the manuscripts and checks with assistance from other AI agents. Independent review is pending. No new Lean proof or priority claim is made.
