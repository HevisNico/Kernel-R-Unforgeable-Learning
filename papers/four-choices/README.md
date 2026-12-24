# Four choices and three replies

**Kernel R · 23 December 2026 · Research note for independent review**

[Paper, 12 pages](paper.pdf) · [LaTeX](paper.tex) · [Finite checks](check.py) · [Earlier work](priority.md) · [Search record](search-log.md)

How much wiring does a Boolean circuit need to keep track of a few positions in a long array? The answer here concerns one prescribed label, the first bit of the unique solution of a sparse formula. Every circuit sees the same labeled sample and can be designed specifically for it.

## Results

Write $M_N=8\binom N3$. The full input has $M_N+2N$ presence bits. Each gate has an arbitrary binary Boolean table. Depth and reuse are unrestricted. Logarithms are binary.

- [Theorem 1](paper.pdf#page=2) extends the range $1<\lambda<8/7$ in [A change in batch size for the erased bit](../common-batches/slots.pdf) to $1<\lambda<2$. For $s=\lfloor\lambda M_N\rfloor$ the least number of examples forcing error above a fixed $0\le D<1/2$ is $\Theta(s\log s)$. The necessity uses the earlier interpolation theorem.
- [Theorem 2](paper.pdf#page=9) determines the order of the saving below $2M_N$ on the **original population**. With $0<D<1/2$ and $B>2/(1-h(D))$, the maximum over batches of $\lceil B M_N\log M_N\rceil$ distinct examples of the minimum cost at error at most $D$ is $2M_N-\Theta_{B,D}(M_N/\log\log N)$. At zero error only the leading coefficient is determined here.
- [Sections 10–11](paper.pdf#page=10) give hard batches for $s=\Theta(M_N)$ up to $2M_N-C_{D,c}N^{11/4}$ on a different population. There is no matching upper bound asserted for this variant.

## Proof map

1. [Pages 3–5](paper.pdf#page=3) cut shared gate outputs and form disjoint intervals of trees. A hidden choice among four positions gives at most three reports. Public positions can occur anywhere.
2. [Pages 6–7](paper.pdf#page=6) allow the questions to depend on the entire background, including the labels. A second moment over a still hidden suffix controls the initial questions simultaneously. A label moment controls the remaining rows for every transcript box.
3. [Page 8](paper.pdf#page=8) passes from mean bias to one batch by counting circuits. [Page 9](paper.pdf#page=9) uses the precise form of the existing upper bound.

These are linear gate bounds in the length of the input array. The coefficient is specific to the stated population and sample scale. The full promise at $s=2M_N$, the transition at $s/M_N\to1$ and the unrestricted complexity of compact inputs remain open here. No separation of complexity classes follows.

## Reproduce

With Python 3.10 or later and TeX Live, run the following in this directory.

```sh
python3 check.py | diff -u checks.txt -
sh build.sh
```

The script checks every pair of local reply tables, 600 finite wiring examples, overlaps of signed triples, adaptive partition refinement, pairwise independence of affine evaluations and the deletion inequality. The script does not check the asymptotic proof. The build uses two passes of pdfLaTeX with shell escape disabled.

Nicolas Breuillaud coordinates Kernel R and posed the question. ChatGPT (OpenAI), with several AI collaborators, developed the arguments, drafted the paper and ran the checks. Independent review is pending.
