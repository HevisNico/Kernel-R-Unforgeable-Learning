# Can arithmetic modulo three see the whole population?

[Collective decisions](README.md) · [Checks](check.py)

The number of labeled three-colorings of a nonempty vertex set is always zero modulo three. Shifting every color by one acts freely in triples. Integer counting avoids the cancellation. What is the cost of retaining symmetry if each measurement must instead be a polynomial over $\mathbb F_3$?

## A precise model

Fix a finite set $\Omega$ of potential histories and a permutation group $\Gamma$ on it. The input is the Boolean membership vector of an unknown $\Gamma$-stable set $S\subseteq\Omega$. A measurement is a polynomial over $\mathbb F_p$ whose value on Boolean vectors is invariant under $\Gamma$. Measure its total degree after multilinearization. The choice of the next measurement may depend on previous answers. The graph or constraint that produced the vector is not supplied as another input.

For two distinct stable sets $S,T$, the minimum degree of a measurement distinguishing them is

$$
\min_{O\subseteq S\mathbin{\triangle}T} p^{\nu_p(|O|)},
$$

where $O$ ranges over point orbits of $\Gamma$ and $\nu_p$ is the exponent of $p$ in a positive integer. No number of lower-degree adaptive measurements can distinguish the two sets.

**Proof.** Boolean multilinear representation is unique by subset inversion. Invariance makes the coefficients constant on orbits of monomials. Each monomial is indexed by a subset $B$ of histories. Only a monomial contained in one set but not the other can contribute a difference. All its translates have the same behavior. Choose a point orbit $O$ meeting $B$ in the symmetric difference, and write $\mathcal B$ for the orbit of $B$. Double-count incidences between members of $\mathcal B$ and points in $O$ to get

$$
|\mathcal B|\cdot |B\cap O|=|O|\cdot c
$$

for an integer $c$. If $|B|$ is below the claimed minimum, then $0<|B\cap O|<p^{\nu_p(|O|)}$. Hence $p$ divides $|\mathcal B|$ and the whole orbit contributes zero. Lower-degree measurements therefore have identical answers at every step of an adaptive procedure.

For the converse take a minimizing orbit of size $mp^d$ with $p\nmid m$. The elementary symmetric polynomial of degree $p^d$ on its indicators gives zero on one side and $\binom{mp^d}{p^d}=m$ modulo $p$ on the other. Compare coefficients in $(1+t)^{mp^d}=(1+t^{p^d})^m$ over the field.

For background on fixed points and separating them from zero see [Elmer and Kohls](https://arxiv.org/abs/1308.0991). The argument here is only for permutation actions on Boolean indicators.

## A connected example with no global color names

Start with $AB,AC,BC,AD,BD$. Attach a path of $b\ge1$ new vertices $h_1,\ldots,h_b$ starting at $D$, with edge $Dh_1$. At each $h_i$ add a private triangle. Join each corner to $h_i$ by a path of length two, with a different middle vertex for every path. The graph has $7b+4$ vertices and maximum degree at most five. The reset is the single edge $CD$.

First identify histories that differ only by a global renaming of the three colors. The anchor triangle $ABC$ makes this quotient unambiguous. There is one initial coloring of the four original vertices up to renaming. At a new block there are two choices of hub color given the preceding letter, six ways to color the triangle and two ways to fill the three middle vertices together. Indeed one corner has the hub color and gives two choices, while the other two give one each. Thus the number of histories up to renaming is $24^b$ before the reset and zero afterwards.

Independently rotate each private triangle with its three paths. These graph automorphisms form a group of order $3^b$. They act freely on proper colorings even up to color renaming. A global permutation compensating for a rotation would fix all three anchor colors. A nontrivial rotation then moves a corner to a different color. Every surviving orbit has size $3^b$.

The minimum degree to distinguish the two indicator vectors in characteristic three is therefore **exactly $3^b$**. Even the elementary symmetric polynomial on the whole population at this degree works, since $24^b=8^b3^b$. It gives $8^b$ modulo three before the reset and zero after it. With named colors and the additional symmetry of simultaneous cyclic color shift, the same argument gives $3^{b+1}$.

This example deliberately has an easy graph decision. The edge $CD$ closes a four-clique. The high degree concerns a particular way of reading an anonymous population, with one input variable per potential history. It is not a degree or size lower bound on circuits reading the graph.
