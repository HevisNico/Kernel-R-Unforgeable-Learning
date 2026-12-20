# When do short cycles predict the next frame?

**A noise threshold for simultaneous observations on networks**

Kernel R · 20 December 2026 · Research manuscript for review

[Paper, 37 pages](paper.pdf) · [LaTeX](paper.tex) · [Finite checks](check.py) · [Expected output](checks.txt) · [Related work](priority.md) · [Search log](search-log.md) · [Research roles and AI use](paper.pdf#page=37)

A lamp sits on each edge. At every step both endpoints toss a coin, shared by all lamps touching that endpoint. A lamp changes according to the parity of those two coins, a fixed unknown switch and an independent error. How many lamps must we read together to learn something about the next frame?

Start with the [six-lamp house](paper.pdf#page=35). Two sensors always see fair coins. Three reveal the triangular roof. Four recover the entire transition law, even though the perimeter has five lamps.

## What do two-frame tensors tell us about a hidden graph?

Take the joint probability table of two consecutive readings on the same labelled set of lamps. Group the first frame into rows and the second into columns. The base-two log of its rank counts the independent cycles contained in that set. We use one such rank for **each** set up to the allowed width.

| Information sought | Conclusion under this rule | Pages |
| --- | --- | --- |
| The cycles and the full prediction loss curve | All labelled ranks suffice when the noise rate is known. The fixed switch parities themselves can change without altering any of those ranks. | [5](paper.pdf#page=5), [29](paper.pdf#page=29) |
| Whether the expanding fraction $\theta$ is zero | Ranks suffice uniformly when $k_m/\log m\to\infty$. For every fixed multiple of $\log m$, some families with fractions zero and one give identical available movies. | [30–32](paper.pdf#page=30) |
| The value of $\theta$ on 3-vertex-connected graphs of diameter at most $D$ | Width $2D+1$ suffices by a cycle basis and Whitney's theorem. | [29](paper.pdf#page=29) |
| The value of $\theta$ on general connected graphs | For any $0<q<1$, networks with fractions $1$ and $q$ can agree on the entire movie law. Every lamp can lie on a triangle. | [33–34](paper.pdf#page=33) |

Here $\theta$ refers to a family of **line graphs**. Lamps are their vertices. The zero test uses the whole family of exact data. It first recovers the limiting fraction of lamps that must be removed to leave uniformly bounded pieces. The paper gives a finite bound on the error in this intermediate quantity.

## How well can we predict on a known graph?

Let $m$ count lamps, $d\ge3$ bound the degree of the underlying graph, and $0<p<1/2$ be the independent flip probability. A moving observer reads at most $k_m$ lamps per frame. The predictor receives the exact laws of all these records and the full current frame. The loss is the expected extra log loss in bits per lamp compared with an oracle that knows the switches.

[Theorem 2](paper.pdf#page=3) gives the condition for this loss to vanish uniformly over graphs.

| Regime | Necessary and sufficient growth of the number of simultaneous readings |
| --- | --- |
| $(d-1)(1-2p)^2\le1$ | $k_m\to\infty$ |
| $(d-1)(1-2p)^2>1$ | $k_m/\log m\to\infty$ |

- [Pages 4–10](paper.pdf#page=4) identify the exact information in adaptive records and bound the residual information by counting the remaining cycles after random erasures.
- [Pages 11–16](paper.pdf#page=11) prove the converse for every fixed multiple of $\log m$. The construction separates the attachment points in a bounded-degree graph while keeping information about one common reference.
- [Pages 17–23](paper.pdf#page=17) compare subdivisions, compute the regular tree limit and its cubic onset, and give the sharp erasure formula.
- [Pages 24–28](paper.pdf#page=24) reduce a repeated two-terminal network to a binary comparison. The criterion uses a squared singular value. The [two drawings on page 27](paper.pdf#page=27) have the same number of independent visible parities at every width and the same $\theta=1$. At ten percent noise one family has vanishing excess loss while the other retains a positive loss per lamp.

The proofs use exact probabilities and unrestricted computation. The number of training samples needed to estimate those probabilities can be large. [Page 5](paper.pdf#page=5) gives a single-cycle example. [Page 36](paper.pdf#page=36) separates the proposed results from the earlier cycle basis and graph capacity results.

## Reproduce

From this directory use Python 3.10 or later with assertions enabled, a POSIX shell and a pdfLaTeX installation with the packages in [layout.tex](layout.tex).

```sh
python3 check.py > actual.txt
diff -u checks.txt actual.txt
sh build.sh
```

The Python checks need only the standard library and use no random draws. They include direct enumeration of three-frame moments, integer matrix elimination, deletion tests, three calculations of the 48-lamp losses and a comparison of the full cycle spaces of 72-lamp networks. Probabilities and counts use integers or fractions where indicated. Entropies and analytic bounds use floating point. The build runs pdfLaTeX twice with shell escape disabled.

The proofs await independent review. The computations check finite examples. Existing Lean results in this repository do not certify these claims.
