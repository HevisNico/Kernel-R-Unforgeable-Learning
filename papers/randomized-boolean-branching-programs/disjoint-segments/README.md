# Disjoint segments and bit prediction

[Research note (PDF)](main.pdf) · [LaTeX source](main.tex) · [Appendices](windows.tex) · [Finite checks](check_segments.py) · [Expected output](results.txt)

How often must an input bit be able to change a segment of a computation? The target is a fixed nonzero linear output bit of inversion in $\mathbb F_{2^n}$, with zero mapped to zero. The program can choose its queries adaptively, revisit any position and use $O(\log n)$ bits of memory.

## Main result

Assume a randomized program takes $T\le n\log^2 n$ steps and achieves accuracy at least $1/2+\varepsilon$ on uniform inputs for fixed $\varepsilon>0$. For each random tape, partition time before seeing the input into consecutive segments of length at most $n^\tau$, where $0\le\tau<1$ is fixed.

Theorem 1 gives the following conclusion with probability at least $2\varepsilon-o(1)$ over the input $x$ and the tape. For $n-o(n)$ input bits $j$, there are $\Omega(\log^2 n)$ distinct segments each with a witness of this form.

- A nearby input $y$ on the same tape reaches a state $p$ at the start of the segment and reads $j$ during it. One may require Hamming distance at most $n^\rho$ for any fixed $0<\rho<(1-\tau)/2$.
- Starting the segment from that same $p$, flipping $j$ changes its exit on both $x$ and $y$.

**The general time bound remains open.** Different segments can have different witnessing runs. Section 6 gives a two-scan parity program with a linear gap between the number of sensitive bit–segment pairs and the number of actual reads. A short common parity summary removes this particular example.

## What gives a time bound

- Section 5.1 obtains $T=\Omega(n\log^2 n)$ when certificates determining the complete segment transitions have expected total size $O(T)$.
- Sections 7–8 use the rank of the parity characters surviving repeated differences. If the entire state at each cut is a cyclic register and each segment acts by a translation or reflection, Theorem 7 gives $T\ge n^{(3-\tau)/2-o(1)}$ without assuming the initial time cap.
- Appendices A–B examine when a window can be replaced while preserving the answer. Two $O(n\log n)$-time examples show how a single read can count at many scales.

## How to check the note

From this directory, use a full TeX Live installation and the [shared layout](../layout.tex). Run the checks with Python 3.10 or later and assertions enabled. They use only the standard library.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
python3 -B check_segments.py > actual.txt
diff -u results.txt actual.txt
~~~

The checks exercise small branching programs, character identities, restrictions and the two-mask argument. The asymptotic claims rely on the mathematical proofs and are submitted for review.

## Related work in Kernel R

The note builds on the [parent paper](../README.md), the cut argument in [#87](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/87), the inverse restriction argument in [#93](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/93) and the translation and character estimates in [#94](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/94). The window test also draws on the comparison of residual functions in [#96](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/96).
