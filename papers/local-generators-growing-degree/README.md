# Local generators for polynomials of growing degree

**Nicolas Breuillaud** · 14 December 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Lean proofs of A, B and C](#lean-proofs) · [Finite checks](local_check.py) · [Recorded output](local_results.txt)

## What can a polynomial see after one seed bit is fixed?

Take a uniform $n$-bit seed. Each of $2n$ public rows reads five distinct seed positions and returns

$$
P_5(a,b,c,u,v)=a+b+c+uv \quad\text{over }\mathbb F_2.
$$

Draw the rows independently and uniformly. After seeing the host $H$, a test may choose a position and a value to fix, or leave the seed unpinned. Theorem A gives absolute constants $\eta,\gamma>0$ such that with probability $1-o(1)$ over $H$,

$$
\max_{\pi}\max_{\deg Q\le \lfloor n^\eta\rfloor}
\left|\Pr[Q(F_H(Z))=1\mid\pi]-\Pr[Q(U)=1]\right|
\le \exp(-n^\gamma).
$$

Here $\pi$ ranges over those choices, $Z$ is the seed and $U$ is an independent uniform output word. The degree range includes every fixed power of $\log n$. The stretch is fixed at two. The sharp stretch for growing degrees remains open.

Theorem B gives the same bound for ordered products of three elements of $A_5$ on a random simple 4-regular host, with $3\mid n$ and $m=4n/3$. The reference word consists of independent uniform group elements. Tests read their one-hot indicators. A pin fixes one **group element**.

Both theorems include a deterministic polynomial-time construction for every sufficiently large admissible length. Section 7 also gives direct row access in time polynomial in $\log n$ on two infinite families.

## Why the pinned images matter

Suppose a fair bit selects one of two public pins and a circuit sees the whole output. Section 8 applies polynomial approximation to bound the prediction advantage by $\exp(-n^{\Omega_h(1)})$ for each fixed depth $h$ and polynomial size in $\mathrm{AC}^0[\oplus]$.

Theorem C separates this computational claim from overlap of the two images. For all sufficiently large $n=30l+3$ it constructs a simple 4-regular host with a designated seed element $z$. A word in the outputs and their inverses recovers $z^3$. The images for $z=g$ and $z=g'$ are disjoint exactly when $g^3\ne(g')^3$. The indistinguishability bound holds for every value of this designated pin and for the unpinned law.

Section 9.5 applies this to the [doubled host in Kernel R](../../learning-manufacture/last-gate/HOST-MAP.md). Fix one copy to the identity and the other to a five-cycle. The two sides have disjoint images, and the map to the state tested by a separator uses only constants and indicator coordinates. An exact separator would predict the pin perfectly.

## Lean proofs

The [Lean companion](../../learning-manufacture/lean/notes/GrowingDegree.md) proves the three main statements with $\eta=10^{-9}$ and $\gamma=\eta/2$. The proofs cover random and explicit hosts for [Theorem A](../../learning-manufacture/lean/GrowingTheoremA.lean) and [Theorem B](../../learning-manufacture/lean/GrowingTheoremB.lean). [Theorem C](../../learning-manufacture/lean/GrowingTheoremC.lean) includes the polynomial test bound, cube recovery and the exact criterion for disjoint images.

For A, Lean uses a finite comparison in place of the Poisson coupling. The circuit applications in §8 require additional arguments in the paper. [Build the proofs and run the audit](../../RESEARCH.md#verification).

## Proof outline

The proof compares two laws of the remaining outputs given the value of one row. An XOR of majorities selects the value of that row. The correlation input is [Theorem 1 of Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola](https://arxiv.org/abs/2609.28839). Their paper also gives general generators for circuits with parity gates. The question here concerns fixed local predicates on public hosts.

- On a tree, random masks sample the conditional law exactly. With successful masks fixed, each visible output coordinate is a constant or a literal of the selector input.
- For Tri-Sum-And, a product slot can force a choice among three possible continuations. The construction reserves random bits before choosing a branch. Section 4 bounds the joint probability of a tree neighbourhood and a failed encoding. Section 5 proves joint uniformity for the exceptional rows by successively removing rows with a private variable.
- For group products, a word over $A_5$ and cancelling masks give the same comparison. A separate construction with two chains forces the identity in Theorem C.

The rank example in Section 8.3 explains why an inverse theorem for exact partition rank with polynomial dependence on the degree would fail at constant bias.

## Direct row access

For $s\ge2$ put $N=2^{3(s-1)}$. The two covers have $(n,m)=(5N,10N)$ and $(3N,4N)$, respectively. These commands print the sizes and seed indices of row 42 using zero-based indexing.

~~~sh
python3 -I -B local_check.py p5 16 42
python3 -I -B local_check.py a5 16 42
~~~

These are indexing examples. The estimates are asymptotic and give no certified security level at these sizes.

## Reproduction

Run from this directory using Python 3.10 or later and pdfLaTeX with the packages listed in the source.

~~~sh
python3 -I -B local_check.py > actual.txt
diff -u local_results.txt actual.txt
export SOURCE_DATE_EPOCH=1797206400
export FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
~~~

The standard-library program checks the masking rules and enumerates 131,072 assignments in a two-step branching example. It tests the two-chain identity on 240 instances covering all 60 pin values and checks all 65,520 rows of both covers for $s=2,3,4,5$. These finite checks complement the [Lean proofs](#lean-proofs).

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../RESEARCH.md#credits) applies to the project as a whole. The code is covered by the [MIT license](../../LICENSE) and the manuscript and other non-code material by [CC BY 4.0](../../LICENSE-docs.md).
