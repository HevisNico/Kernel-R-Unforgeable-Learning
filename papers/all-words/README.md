# Small circuits and costly rejections

**Kernel R · 31 December 2026 · Research notes for independent review**

[Main paper, 21 pages](paper.pdf) · [LaTeX](paper.tex) · [What every membership circuit must do, 14 pages](circuits.pdf) · [LaTeX](circuits.tex) · [Layout](layout.tex)

[Correct only on the promise, 22 pages](promise.pdf) · [LaTeX](promise.tex) · [Supplement checks](promise.js) · [Results](promise-checks.txt)

[What must shared gates remember?](sharing.pdf) (25 pages) · [LaTeX](sharing.tex) · [Checks](verify-sharing.sh) · [Results](sharing-checks.txt)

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

## Circuits correct only on the promise

The [supplement](promise.pdf) keeps the host of [the earlier two-projection paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/170). Write $n$ for the number of vertices in its cubic base and $N=\Theta(n)$ for the number of physical ports. Theorems A–C apply for **every** $1\le k\le n$, with completely arbitrary answers off $\Pi_k$.

- **One connected set, pages 2–10.** Any verifier with at most $cn/\log n$ instructions has a literal projection for its existential predicate, using one fixed set of full variables for all data. Each rejection has residual cost $2^{\Theta_{\mathbb K}(N)}$ over every fixed finite field. The varying ports can avoid any prescribed sufficiently small fraction of the inputs.
- **General circuits, pages 11 and 16–19.** Set $H(N)=(\log N)^3\log\log N$. A positive fraction of the ports each have $\Omega(N^2/H(N))$ paths to the output. Thus formulas need $\Omega(N^3/H(N))$ leaves. A separate count forces $6570n$ distinct input ports and at least $6570n+6(n+2)-O(1)$ binary AND and OR gates even with free complements.
- **Repetition, pages 12–15.** In negation normal form, take both children at AND and one child at OR. A port's load is its maximum number of occurrences in such a formal proof tree, counting both signs. A fixed load bound outside a sufficiently small fraction of ports forces $2^{\Omega(N/\log N)}$ nodes, including for decomposable circuits. Any polynomial-size circuit would have to exceed $(1/16-\delta)\log_2 N$ at a positive fraction of the ports for each fixed $0<\delta<1/16$.
- **All displays on many supports, pages 20–21.** For specified host choices and sufficiently large constant cutoff or higher up to $n$, one linear circuit works on exponentially many supports despite exponential cost on every promised rejection there.

Paths can share gates. Different ports can attain their maximum load in different trees. The unrestricted gate bound remains linear.

## Counting distinct shared gates

[What must shared gates remember?](sharing.pdf) asks what survives when paths can reuse the same gate. The host, the range $1\le k\le n$ and the arbitrary answers outside the promise are unchanged.

**One distribution for every circuit.** Record the values $Z$ of the internal gates used at least twice. For either answer $b$, put $h_b=-\log_2\max_z\Pr[Z=z\mid F=b]$. There is one distribution of promised words, chosen before seeing the circuit, on which every correct extension of size $s$ satisfies

$$
s(1+h_b)^2 \ \ge\ N^3/(\log N)^{O(1)}.
$$

A copy of a known bit adds no information. For example, size at most $N^2$ requires at least $\sqrt{N}$ shared gates up to logarithmic factors. On this same distribution, the result for circuits with a fixed advantage over guessing uses joint Shannon entropy. The proof uses independent tables with parity addresses and a tensor product of random sign vectors.

| Pages | Result |
| --- | --- |
| [2–8](sharing.pdf#page=2) | Count the first gate to notice a change. The new projections increase the unconditional input count to $555570n$ and the gate count to $555570n+6(n+2)-O(1)$. |
| [9–17](sharing.pdf#page=9) | Stop at any gate set. Bound the largest probability of a transcript even given the answer. Count only shared gates computing functions of high formula complexity in Corollary 5. |
| [18–20](sharing.pdf#page=18) | Allow arbitrary repetition before fixing gate values. If $o(N/\log N)$ fixed gates suffice and each resulting record admits a check of size polynomial in $s+N$ with bounded formal load as specified in Theorem 6, size is $2^{\Omega(N/\log N)}$. |
| [21–24](sharing.pdf#page=21) | Equality tests across arbitrary cuts give linear treewidth with one vertex per port. If the graph on gates alone has treewidth at most $N^{1-\delta}$ for fixed $0<\delta<1$, then $\Omega(N)$ ports each feed $\Omega_\delta(\log N)$ distinct gates directly. |

The gate count uses $n$ base vertices with a large constant in the conversion to $N$ ports. It remains linear. The table predicate itself has a small circuit. Neither the information estimate nor the treewidth bound excludes polynomial size for the whole promise.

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

The verification archive covers the original nine Python programs. The supplement uses a separate self-contained [Node.js script](promise.js). The shared-gate note has three further Python checks run by the separate shell script below. The build checks all four manuscripts.

~~~sh
sh verify.sh
sh verify-sharing.sh
node promise.js | diff -u promise-checks.txt -
sh build.sh
python3 -B bundle.py
~~~

Nicolas Breuillaud coordinates Kernel R and proposed testing the lower bound on the whole cube. ChatGPT (OpenAI) developed the arguments and prepared the manuscripts and checks with assistance from other AI agents. Independent review is pending. No new Lean proof or priority claim is made.
