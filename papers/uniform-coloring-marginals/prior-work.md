# Comparing local supports and uniform marginals

[Preprint](marginals.pdf) · [Search log](searches.csv) · [Reproduction](README.md#reproduction)

This note records targeted comparisons as of 16 December 2026. Terminology ranges from graph homomorphisms and constraint satisfaction to locally simulatable encodings. The search does not establish priority.

## Observations of a random encoding

[Ishai, Sahai and Wagner](https://web.cs.ucla.edu/~sahai/work/circ-rerevised.pdf) study circuit computations whose internal values can be partially observed. [Gur, O'Connor and Spooner](https://arxiv.org/abs/2403.11941) introduce locally simulatable encodings in their work on perfect zero-knowledge PCPs. A common mathematical question is whether the distribution of a small observation of an encoding depends only on limited information about its input.

The issue for the graph reduction here is the choice of distribution. Each proper coloring has weight one. A randomized procedure producing some colorings with a desired law on small sets would leave open what happens under the uniform law on **all** proper colorings. Pages 5–6 give equal-sized sets of lifts and a bijection. Pages 7–9 control multiplicities after the triangle-free transformation.

## Counting graph colorings

[Barbanchon](https://doi.org/10.1016/j.tcs.2004.02.003) studies parsimonious reductions to graph 3-colorability with color permutations taken into account. This is relevant to the palette-based local checks. The present graph uses labeled colors, tracks the six palette choices and permits different source assignments to have many lifts. The number of lifts per assignment is constant.

[The last dimension of the 3-coloring span](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/98c83a33287ac551512752ee09b3ae416fe1a63b/papers/three-coloring-span/span.pdf) supplies the idea of three copies with shared terminals and private vertices furnishing linear directions. Its 13-vertex switch has variable completion counts. Its star can activate all three copies simultaneously. Both features matter when measuring frequencies. The new selector forces exactly one active copy, and a product of 28 small pieces makes the switch count constant in each legal mode.

[Local observations and the 3-coloring span](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e39372590f92026b97a242d86048eef050974c8d/papers/local-coloring-profiles/profiles.pdf) gives equality of the sets of tuples that occur for each attainable sum. The graph in this paper uses a different interior construction. Its conditional laws agree on every set of the prescribed size. The graph, and therefore its exact marginal tables, can depend on the input. The reduction concerns the difficulty of deciding full rank with the tables supplied.

## Real polynomials

[Sherstov](https://web.cs.ucla.edu/~sherstov/pdf/opthshs.pdf) discusses threshold degree and its dual characterization. The use of matching moments to rule out strict sign separation is standard. Here the two measures arise by conditioning the graph's own uniform law. The polynomial receives all vertex color indicators, including auxiliary ones. Its input is a coloring, whereas the rank problem takes a graph and additional data.

The scope of the main claim is the combination of exact uniform marginals, explicit zero-sum witnesses, the rank promise and a triangle-free graph with every legal pair extendible. The counting formula and the marginal algorithm are separate. A common denominator equal to the full coloring count is never required as input.
