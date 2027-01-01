# Small circuits and costly rejections

**Kernel R · Updated 1 January 2027 · Research notes for independent review**

[Main paper, 21 pages](paper.pdf) · [LaTeX](paper.tex) · [What every membership circuit must do, 14 pages](circuits.pdf) · [LaTeX](circuits.tex) · [Layout](layout.tex)

[Correct only on the promise, 22 pages](promise.pdf) · [LaTeX](promise.tex) · [Supplement checks](promise.js) · [Results](promise-checks.txt)

[What must shared gates remember?](sharing.pdf) (25 pages) · [LaTeX](sharing.tex) · [Checks](verify-sharing.sh) · [Results](sharing-checks.txt)

[Which gates does a proof use?](active.pdf) (22 pages) · [LaTeX](active.tex) · [Checks](verify-active.sh) · [Results](active-checks.txt)

[Which gate, and what value?](joint.pdf) (29 pages) · [LaTeX](joint.tex) · [Checks](verify-joint.sh) · [Results](joint-checks.txt)

[Who chooses the grouping?](grouping.pdf) (21 pages) · [LaTeX](grouping.tex) · [Checks](verify-grouping.sh) · [Results](grouping-checks.txt)

[Which circuit admits a small cut?](beyond.pdf) (20 pages) · [LaTeX](beyond.tex) · [Checks](verify-beyond.sh) · [Results](beyond-checks.txt)

[How many partitions can one circuit serve?](switches.pdf) (23 pages) · [LaTeX](switches.tex) · [Checks](verify-switches.sh) · [Results](switches-checks.txt)

[Which partitions can a proof cut recover?](routing.pdf) (28 pages) · [LaTeX](routing.tex) · [Checks](verify-routing.sh) · [Results](routing-checks.txt)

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

## Which gates does a proof use?

The [note on active proofs](active.pdf) asks what happens when a circuit chooses a justification of the **actual answer** separately for each input. A proof follows both children when necessary and one forcing child otherwise. It can copy some gates and share others. Identify the leaves for the same source bit across signs and the eight physical copies.

For one fixed projection into $\Pi_n$, sample valid displays as on [page 2](active.pdf#page=2). The projection includes a programmable question. For each fixed question and each correct circuit of $s$ gates, on all but $2^{-\Omega(m)}$ of the sample **every** proof has treewidth

$$
\Omega\left(\frac{m}{\log(2+s/m)}\right).
$$

Here $m$ counts the data bits used to measure width. It is $\Theta(N/\log N)$ on a prescribed host of #170 and can be $\Theta(N)$ if the host is chosen for the verifier. These are asymptotic results with very large constants.

| Pages | Result |
| --- | --- |
| [3–9](active.pdf#page=3) | Fixing a small set of gate names gives small components on exponentially few samples, even if the proof and additional data deletions vary. In every fully unfolded proof of a small circuit, a linear number of distinct bits must be read twice or more, except on exponentially few samples. The counting step invokes [Xiao and Huang, Lemma 15](https://arxiv.org/pdf/2612.38952). |
| [10–12](active.pdf#page=10) | The same distribution also forces a size–entropy tradeoff for values of fixed shared gates. A record with $o(m)$ bits of information and a separate sound check per record requires superpolynomial check size if each assigned word admits a cut of $o(m/\log m)$ names as in Theorem 6. |
| [13–15](active.pdf#page=13) | One selected gate per block can encode an entire assignment through its name. For every fixed $\lambda>0$, polynomial overhead suffices to admit a proof of width at most $\lambda m/\log m$ on every sample, preserving the original circuit on **all** $2^N$ words. The overhead degree can depend on $\lambda$. |
| [16–17](active.pdf#page=16) | Completing the verifier graph to a cubic expander gives a linear scale for this choice of host. |
| [18–21](active.pdf#page=18) | For any Boolean circuit on $n_0$ bits, an equivalent circuit with $O(s+\lceil n_0/k\rceil 2^k)$ gates admits a proof of width at most $\lceil n_0/k\rceil+3$ on **every input**. One true gate per used block suffices for both answers. |

**An exact tradeoff up to constants.** Fix a size budget $S$. First choose the circuit, then take the worst input and the least width among proofs for that input. For a nonuniform family of functions with linear-size circuits, the optimal width is $\Theta(1+n_0/\log(2+S/n_0))$ for every $S\ge K n_0$ with a sufficiently large absolute $K$ (Corollary 11). The upper bound permits partial unfolding of the proof. The number of gates in a proof after unfolding can exceed the circuit size.

The sharp width bound allows polynomial size. The programmed question remains in the projected image when all the auxiliary tests are fixed. The unrestricted size bound is still open.

## Which gate, and what value?

Theorem 10 in [the proof note](active.pdf#page=18) allows one true gate per block to convey an entire word through the choice of its name. The [new note](joint.pdf) records the pairs $R=(D,v)$ of names and actual values. Its information on the sample is $I(R)=-\log_2\Pr[D]-\log_2\Pr[v\mid D]$. The projection still carries an arbitrary programmed question. The tag is strengthened on [page 3](joint.pdf#page=3).

**Individual proofs.** At a fixed tag and parity, compare each named gate to its claim on every input of the opposite answer. For any correct $s$-gate circuit, except on a fraction $2^{-\Omega(m)}$ of the sample, every successful proof cut has comparison rank $d$ satisfying

$$
d\log_2(e(s+1)/d)=\Omega(m)
$$

simultaneously over every field. The cut may contain arbitrarily many names. Success means that removing them and a small fraction of data vertices leaves components with at most $\varepsilon m$ data bits each, as specified on [page 4](joint.pdf#page=4). Rank $o(m/\log m)$ on some successful cut for each word in a fixed positive fraction would force superpolynomial size.

**A second rank after recording the gates.** [Theorem 12](joint.pdf#page=22) applies to a tensor testing small partial assignments against the remaining gate equations. In one balanced flattening, minimize matrix rank over all fields and all weights with the prescribed support. Let $D_R$ be the maximum of these minima over the slices and initial data used for the record. Then

$$
I(R)+\log_2 D_R=\Omega(m).
$$

For a record with $o(m)$ bits of information, some such tensor has exponential ordinary tensor rank over every field. The proof allows the groups of data bits to vary with the witness. It adapts the eight segments of [Xiao and Huang, Section 4](https://arxiv.org/pdf/2612.38952) using matrices of mixed witnesses, sparse products of rows and a mutual information argument. This tensor tests the allocation of gate checks. The host's residual tensor concerns products certifying a rejection.

| Pages | Result |
| --- | --- |
| [5–10](joint.pdf#page=5) | A triangular minor, an adaptive policy paying only for split answers, and a distinct rank for equations after fixing all outgoing gate values. |
| [11–16](joint.pdf#page=11) | A sound check of an entire class satisfies $I(R)+w_R+1+\log_2 n_R\ge m-3\log_2 r$ for width $w_R$ and $n_R$ bags. The tradeoff can be realized with any split between names and values. |
| [17–18](joint.pdf#page=17) | Every candidate gate can be true on every sampled word. Single flips with fixed tags distinguish the chosen gates on opposite answers. |
| [19–27](joint.pdf#page=19) | Fractional covers, arbitrary field weights, the eight mixed matrices and a separate exponential bound under a syntactic product restriction on arithmetic circuits. |
| [28](joint.pdf#page=28) | With $t$ blocks the guarded construction has $I(R)=m$ and exact minimum flattening rank $2^t$. It preserves all physical words for any programmed question. |

**The remaining issue.** Taking blocks of order $\log m$ costs polynomial overhead. Large tensor rank can coexist with that overhead. For a constant programmed question the projected test itself has a polynomial-size circuit. The lower bound for unrestricted size on the full connected promise remains open.

## Who chooses the grouping?

[The new note](grouping.pdf) fixes the circuit first. On a word where changing any single data bit reverses the answer, pair the $m$ data positions uniformly at random. Identify the two vertices of each pair in an actual proof. The proof and the names of the gates to remove can depend on the pairing. Require that after removal no component contain two different pairs. The circuit still has to answer all original single-bit changes.

With no deleted pairs, [Theorem 5 of the grouping note](grouping.pdf#page=8) gives the following sharp lower bounds up to $o(m)$ for almost every pairing. They hold for every proof, for the number of removed names, and for both ranks of the single-change matrices over every field. The exponents allow subpolynomial factors in the size budget.

| Size at most $m^{c+o(1)}$ | Required rank | Leading information cost at the optimum |
| --- | --- | --- |
| $1\le c<2$ | $m/2$ | $0$ |
| $2\le c<3$ | $m/3$ | $(m/3)\log_2 m$ |
| $3\le c$ | $m/4$ | $(m/2)\log_2 m$ |

The information is about the grouping at a fixed input. All candidate gates can be true. One equivalent circuit chosen before the pairing attains these rates on the projection, given an original circuit within budget. The transformation preserves all physical words.

- [Pages 3–9](grouping.pdf#page=3) connect the test to the original Theorem 5 and count only the gates that first see many changes. For growing class sizes and $q/k=m^{\alpha+o(1)}$ with fixed $\alpha>0$, sublinear rank on a sufficiently large fraction of groupings forces superpolynomial size. Here $q$ counts classes and $k$ limits classes per component.
- [Pages 10–16](grouping.pdf#page=10) give matching catalogues, an independent exchange test and a bound on serving multiple requests from one observation.
- [Pages 17–20](grouping.pdf#page=17) allow the question to be split across both sides of the matrix. With one class per component the rank is at least $2^q$ times the minimum rank of a matrix with the prescribed question support, even when the record is hidden.

The restriction on cuts matters. The rank for the allocation of checks can already be exponential for parity. The lower bound on unrestricted circuit size on the connected promise remains open.

## Which circuit admits a small cut?

[The eighth note](beyond.pdf) asks whether near-minimal size forces the small cuts required by the grouping argument. Let $s_\star$ be the minimum on the entire promise or on the full physical cube. The experiment has $m=\Theta(N/\log N)$ data positions. Use $m=qr$, $q=o(m)$ and $R=q/k=m^{\alpha+o(1)}$ for fixed $\alpha>0$.

- **[Pages 5–9](beyond.pdf#page=5)** give a converse. A single circuit of size $(1+o(1))s_\star$ admitting rank $o(m)$ for a fraction at least $2^{-o(m\log m)}$ of groupings exists exactly when $\log s_\star/\log N\to\infty$. The construction serves every grouping. When $u=\log s_\star/\log R\to\infty$ and $uR=o(m)$, the best threshold is $(1-\gamma+o(1))m/u$, allowing deletion of at most $\gamma q$ labels. Corollary 4a gives the leading exponent of the success fraction for smaller budgets.
- **[Pages 10–13](beyond.pdf#page=10)** show why the quantifier over circuits matters. Starting with any correct circuit, add $O(m\sqrt{\log m})=o(N)$ gates and keep all physical answers unchanged. Every successful cut now has both ranks at least $(1-\gamma-o(1))m$ for every grouping. Inverting one of the forced raw conjunctions changes the answer at the sample.
- **[Pages 14–19](beyond.pdf#page=14)** compute the exact minimum $\mathcal C(Q)+3m+3$ on the entire programmed image with both control bits free, in the signed binary basis. This gives a size comparison between two hosts by using membership on the smaller one as $Q$. On a different image, a circuit of exactly minimum size can force linear rank for every grouping in the specified experiments.

The equivalence leaves the superpolynomial size bound open. Neither formula for a projected minimum determines the minimum on the whole connected promise.

## How many partitions can one circuit serve?

[The ninth note](switches.pdf) returns to `spine_mem`. Its hypothesis asks for an obstruction at some size for every degree. We study how many partitions admit proof cuts of the smallest possible single-change rank in one circuit fixed before the partition.

- **[Pages 3–13](switches.pdf#page=3)** use the host choices of Theorem D of the supplement. Each of exponentially many supports carries a full square native Exact Cover slice $Q_t$. Switching one position exchanges full and pinned variables and changes 2,832 ports. For each fixed $0<\delta<1$, permuting $O(N^\delta)$ ports takes these supports to a family on which one linear circuit works on every promised display. On the two canonical images the exact signed gate minima differ by $\mathcal C(Q_t)+1$. Every canonical rejection on either side has exponential residual cost. Proposition 2 distinguishes two cases on the other displays.
- **[Pages 14–20](switches.pdf#page=14)** take $m=qr$ fully sensitive switches, with $q$ even and $r=\lfloor\sqrt{\log_2\log_2 N}\rfloor$. With no deleted labels and at most one class per remaining component, each of the two ranks is at least $q/2=o(m)$. At equality the list of first-changing gates determines the unlabelled partition. A catalogue of paired classes attains the resulting count up to $O(m)$ bits for a prescribed experiment.
- **[Pages 21–23](switches.pdf#page=21)** give an exact optimizer serving just one partition on the canonical image and return to the original experiment of [Which circuit admits a small cut?](beyond.pdf). For that experiment a single circuit within $1+1/r$ of the minimum on the entire promise or cube attains both ranks $q/2$ on at least $2^{(1/2-o(1))q\log_2\log_2 N}$ partitions at every sample.

On the specified sequence of hosts, serving $q^{\omega(q)}$ partitions at this rank on a subsequence is equivalent to `MemLowerBound`. The unconditional count leaves that growth rate open.

## Which partitions can a proof cut recover?

[The tenth note](routing.pdf) keeps the circuit size budget $(1+1/r)s_\star$ and the same $m=qr$ switches. Put $h=q/2$. Every count fixes one circuit before choosing a partition.

- **[Pages 3–13](routing.pdf#page=3)** stop the list of first-changing gates after any number of pivots. If $P_k=(2kr)!/((r!)^{2k}(2k)!)$, the maximum count at both ranks $h$ has logarithm $\sum_{k=1}^h\min\{\log(s_\star/h),\log(P_k/P_{k-1})\}+O(q\log r)$. The lower bound uses the same partitions on every experiment. A separate estimate bounds the gate cost of covering every partition.
- **[Pages 14–21](routing.pdf#page=14)** recover $h$ blocks of $2r$ rows from the frozen column space alone at rank $h$. The exact maximum number of partitions sharing one such space is $(\binom{2r}{r}/2)^h$. One circuit attains it with both matrices fixed. Allowing the input word to vary gives another construction with $2^{\Omega(q\sqrt{\log N})}$ partitions, only one per designated experiment. The deleted names and their values stay fixed.
- **[Pages 22–27](routing.pdf#page=22)** give an equivalent test for `MemLowerBound` on the specified sequence. At a prescribed experiment choose any $h$ gates in the fixed topological order. Assign each sensitive position to the first chosen gate changing there. Count distinct unlabelled partitions obtained when every gate receives exactly $2r$ rows. The target is $q^{\omega(q)}$ on a subsequence. Neither a proof search nor a rank computation is needed for this version. The count at the required scale remains open.

The relaxation using frozen evaluations tolerates rank $h+O(q/r)$ when every column has weight at most $2r$. [The parity examples](routing.pdf#page=24) show why increasing that allowance or dropping the pivot requirement from the basis test can invalidate the size inference for arbitrary circuits.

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

The verification archive covers the original nine Python programs. The supplement uses a separate self-contained [Node.js script](promise.js). The shared-gate note has three further Python checks run by the separate shell script below. The notes on active proofs and on joint records each have four separate checks. The grouping, minimum-size, support and routing notes each add three checks. The build checks all ten manuscripts.

~~~sh
sh verify.sh
sh verify-sharing.sh
sh verify-active.sh
sh verify-joint.sh
sh verify-grouping.sh
sh verify-beyond.sh
sh verify-switches.sh
sh verify-routing.sh
node promise.js | diff -u promise-checks.txt -
sh build.sh
python3 -B bundle.py
~~~

Nicolas Breuillaud coordinates Kernel R and proposed testing the lower bound on the whole cube. ChatGPT (OpenAI) developed the arguments and prepared the manuscripts and checks with assistance from other AI agents. Independent review is pending. No new Lean proof or priority claim is made.
