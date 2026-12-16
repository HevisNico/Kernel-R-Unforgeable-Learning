# Local information, span and proof degree

[Preprint](profiles.pdf) · [Search log](searches.csv) · [Reproduction](README.md#reproduction)

This is a targeted comparison as of 16 December 2026. Terminology differs across constraint satisfaction, graph coloring, database theory and proof complexity. The searches do not establish priority.

## Which partial assignments extend?

[Gottlob, On Minimal Constraint Networks](https://www.cs.ox.ac.uk/files/4439/GottlobMinimalCP11.pdf) describes the representation of a solution relation by projections and the complexity of finding solutions given such a network. Here the input to the rank question already contains a full solution for every listed tuple and a linearly independent list of solutions. The open decision on that input is whether the list can gain a dimension.

[Abramsky, Gottlob and Kolaitis](https://ijcai.org/proceedings/2013/73) study robust constraint satisfaction, including graph 3-colorability. [Ham and Jackson](https://arxiv.org/abs/1611.00886) obtain promise gaps between no solutions and robust satisfaction under local compatibility tests. In the present construction both possible outputs have many solutions. For sets larger than pairs we supply exact projections. We do not claim that every proper partial coloring extends. Even uncolored neighbors outside the observed set can prevent an extension.

## Which steps come from the earlier span paper?

The triangle implication is classical, for example [Erickson, Section 12.10](https://jeffe.cs.illinois.edu/teaching/algorithms/book/12-nphard.pdf). [The last dimension of the 3-coloring span](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/98c83a33287ac551512752ee09b3ae416fe1a63b/papers/three-coloring-span/span.pdf) supplies the accumulator, the 13-vertex switch, the three-copy transformation and its span and pair properties. Its Theorem 4 is used in the proof of Theorem 2 here. This is a dependency on a research preprint, with the exact revision linked for review.

In that earlier construction one can observe four vertices, namely the two selectors of one copy and its accumulator endpoints. When the selectors agree the two endpoints reveal the sum. The stronger observation claim here requires an additional construction between the accumulator and the last three copies. The main question for comparison is whether a transformation of an arbitrary terminal relation makes every observation of $s$ vertices factor through at most $s$ terminals, including observations inside the transformation itself.

## Which axioms may the proof use?

[Lauria and Nordström](https://arxiv.org/pdf/2306.00125) give a polynomial calculus lower bound for non-colorable source graphs in Theorem 3.7. We use their Boolean indicator equations (2.2a)–(2.2c) over the three-element field. Their local substitution argument also underlies the transfer in the preceding Kernel R paper.

In the new proof the target graph is colorable. Every equation true on its colorings and supported on fewer variables than the candidate identity can be supplied as an axiom. An arbitrary such equation need not be an edge equation or come with a low-degree derivation. Page 9 constructs a genuine target coloring for observations arising from each proper assignment on the relevant source vertices. This is what permits the enlarged set of axioms.

The bound concerns maximum degree in polynomial calculus over $\mathbb F_3$. It gives no running-time lower bound for unrestricted algorithms, and the observation threshold concerns queries to an unknown coloring. Neither is a resolution of P versus NP.
