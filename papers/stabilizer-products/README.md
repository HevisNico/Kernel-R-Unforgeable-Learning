# Local stabilizer codes on graphs and their Cartesian products

**Kernel R · Research preprint · 23 December 2026**

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Bibliography](references.bib) · [Prior work and attribution](PRIORITY.md) · [Internal proof review](REVIEW.md) · [Search log](searches.csv)

Place one qubit on each vertex and allow each commuting Pauli generator to act inside a fixed-radius ball. Which fraction of the physical qubits can encode logical qubits at growing distance?

For a bounded-degree graph sequence $\mathcal G$ and a fixed-degree regular sequence $\mathcal T$ of degree at least three and diverging girth, the manuscript proves

$$
Q_{\mathrm{CSS}}(\mathcal G\square\mathcal T)
=Q_{\mathrm{stab}}(\mathcal G\square\mathcal T)
=\theta(\mathcal G).
$$

The symbol $\square$ denotes the Cartesian graph product at matched indices. The expanding fraction $\theta$ is also the optimal [classical local rate](https://doi.org/10.5281/zenodo.25321004). The supremum permits subsequences and a different finite radius for each target rate. All physical sites count, including sites fixed by single-qubit checks.

The proposed one-factor converse fails. The sequence $\mathcal T$ has expanding fraction one and stabilizer rate zero. Its square has CSS rate one as a supremum. The single-host question has an exact algebraic test, with an exponential search cost.

### What changes on a single chip?

For a given host $G$, check radius $r$ and target distance $d$, [Section 9](paper.pdf#page=14) determines the largest possible number of logical qubits. When $d$ exceeds the largest check ball, an auxiliary simple graph on the same sites determines the entire local stabilizer space. Otherwise a binary subspace must also be chosen. The two cut tests apply at every distance. The CSS version uses bipartite witnesses, with a split subspace in the unrestricted finite rule.

On five sites a full ball or two distinct four-site balls are necessary and sufficient for one logical qubit at distance three. The paper gives four explicit generators for $K_{2,3}$. The single-host criterion leaves open a characterization of zero rate by geometric decompositions alone.

The geometric results also cover cycle fibers joined by arbitrary rotations and reflections over a high-girth base. At fixed radius and bounded degree, all admissible stabilizer codes satisfy $kd=O(N)$. An explicit CSS placement attains this order for a regular base of fixed degree at least three when the fiber length $m\ge 6$ satisfies $\lfloor m/2\rfloor\le\operatorname{girth}(T)/5$ and the base girth exceeds ten.

### Finite layouts and noisy memory

[Theorem 19](paper.pdf#page=23) rules out a distance-three stabilizer code encoding even one qubit on any radius-one host of maximum degree three without triangles or squares. At radius two a component of size at least five always suffices. The obstruction allows repeated centers and arbitrary Pauli generators. Noncommuting gauge measurements fall outside it.

The [archived Brisbane graph](data/brisbane.csv) has 127 sites and 144 undirected couplings. The following placements use the same graph with different radius and distance targets. Every row counts all physical sites. Overlapping checks on the active sites more than double the number encoded by disjoint five-site blocks at radius two.

| Radius | Distance | Logical qubits achieved | Construction |
| ---: | ---: | ---: | --- |
| 1 | 3 | 0 | Exact obstruction |
| 2 | 3 | 25 | Perfect five-qubit blocks |
| 2 | 3 | 49 | [Exact optimum in the matching class with fixed leaves](data/brisbane49.csv) |
| 2 | 3 | 50 | [Pauli checks on 126 active sites and one fixed site](data/brisbane50.csv) |
| 2 | 3 | 51 | [Pure code on all 127 sites](data/brisbane51.csv) |
| 4 | 3 | 49 | Length-15 Hamming blocks |
| 6 | 3 | 84 | Length-31 Hamming blocks |
| 6 | 5 | 44 | Length-31 BCH blocks |
| 6 | 6 | 30 | Extended length-32 BCH blocks |

[Theorem 24](paper.pdf#page=38) proves **$51 \le k_G(2,3) \le 59$**. The unrestricted optimum remains open. The optimum is **51** for a pure code through weight two admitting a local independent generating list with at most one row per center and one at each of the 54 primary vertices except possibly 10 and 116. The two exceptional centers and all nonprimary centers are optional. [Pages 42–44](paper.pdf#page=42) specify the set and the finite proof. A static distance-three placement corrects one arbitrary physical-qubit error under ideal recovery. The [routed memory](paper.pdf#page=29) is a separate one-logical-qubit layout. Its nearest-neighbor syndrome circuit on the Brisbane topology uses 13 data, 12 readouts and 40 relay sites. No hardware experiments were performed.

[Theorem 20](paper.pdf#page=26) gives exact design by dynamic programming given a tree decomposition covering the allowed balls. Its dependence on bag size is very large. The supplied path implementation and the whole-block matching procedure serve different tasks. A failed matching with prescribed centers cannot rule out a code.

### From one chip to a graph construction

[Theorem 21](paper.pdf#page=30) characterizes a class of presentations on the graph obtained by inserting one new site on each edge of a simple graph $H$ of girth at least five. Put one independent generator at each original vertex and one at each midpoint of an edge of a matching $M$. Require the active code to be pure through weight two. The following conditions together are necessary and sufficient at radius two.

1. All degrees in $H$ are at least two.
2. Unmatched vertices are pairwise at distance at least three in $H$.
3. If both endpoints of a matching edge have unmatched neighbors, neither endpoint has degree two.

There are $|E(H)|-|M|$ logical qubits. The construction has distance exactly three, with a logical triple on each matching edge. [Page 34](paper.pdf#page=34) gives a binary optimization over vertices and edges. For base degrees between two and $b$, $b\ge3$, [Corollary 22](paper.pdf#page=35) gives the sharp rate $b^2/((b+1)(b+2))$ in this class. At degree three the rate is $9/20$. Equality requires a regular base with a perfect 1-code whose complement has a perfect matching. The fixed distance and the degree dependence matter in interpreting this statement.

[Theorem 23](paper.pdf#page=36) gives an upper bound for **any** permitted family of check supports, including degenerate stabilizers. On Brisbane its integer cover has minimum cost 67. The pair cover relaxes the Pauli compatibility conditions. A second bound on [pages 40–42](paper.pdf#page=40) uses commutation between different branches at a vertex. The resulting integer certificate forces rank at least 68 even with repeated centers and low-weight stabilizers.

### What survives at growing distance?

For once-subdivided bases of girth at least five and maximum degree $b\ge 3$, every nonzero code at radius two has $d\le 2b+1$. The same argument gives $d\le 10$ for the linked Brisbane graphs on page 50 with degree at most three and girth above eight.

[Theorem 25](paper.pdf#page=45) gives explicit logical representatives and a reverse map for the matching construction. [Theorem 26](paper.pdf#page=47) permits larger fixed radii and imposes the inner stabilizers. On the specified graphs built over $\mathcal G\square\mathcal T$ the exact optimized rate is $(k_0/n_0)\theta(\mathcal G)$, with $k_0$ free coordinates among $n_0$ sites per product vertex. The ratio is $b^2/((b+1)(b+2))$ for the regular construction and $51/127$ for the Brisbane cells. These results concern graph sequences. No single 127-site chip can have distance tending to infinity.

[Proposition 27](paper.pdf#page=49) chooses logical axes to attain the product distance in a layered concatenation. The [five-cell example](paper.pdf#page=50) uses four added couplings and has parameters $[[635,51,9]]$ with maximum listed radius 18. The verifier constructs 584 independent commuting checks, tests their supports and exhibits an anticommuting logical pair. The distance lower bound uses the proof in the paper. Neither this example nor the 51-qubit witness includes a noisy extraction circuit.

## Reading guide

| Pages | Contents |
| --- | --- |
| [1–3](paper.pdf#page=1) | Results, order of limits, power bounds and the distance profile |
| [4](paper.pdf#page=4) | Relation to previous work |
| [5–6](paper.pdf#page=5) | Routed local centralizers and the loss from discarding generators |
| [7–8](paper.pdf#page=7) | Short-cycle criterion, exceptional checks and finite product converse |
| [9–11](paper.pdf#page=9) | Disjoint placement, rectangular hypergraph product and matching lower bound |
| [12–13](paper.pdf#page=12) | Powers, the exact high-girth value and all intermediate rates |
| [14–15](paper.pdf#page=14) | Single-host criterion, all-distance version and proof |
| [16–17](paper.pdf#page=16) | Five-site classification and asymptotic cut test |
| [18–19](paper.pdf#page=18) | Independent cuts inside overlapping regions and the bundle bound |
| [20–22](paper.pdf#page=20) | Cycle fibers, geometric placement, commutation and distance |
| [23–25](paper.pdf#page=23) | Finite incidence bound, exact one-hop obstruction and proof |
| [26–27](paper.pdf#page=26) | Bounded-width design, the path solver and matching certificates |
| [28–29](paper.pdf#page=28) | Fixed Brisbane graph, block parameters and a separate routed patch |
| [30–33](paper.pdf#page=30) | Exact matching criterion, boundary correction and distance-three logical operators |
| [34–35](paper.pdf#page=34) | Binary design program, sharp rate at bounded degree and exact cycle examples |
| [36–37](paper.pdf#page=36) | Integer cover for arbitrary support families and certificate inequality |
| [38–39](paper.pdf#page=38) | Brisbane witnesses, restricted optimum and unrestricted interval |
| [40–42](paper.pdf#page=40) | Bound for arbitrary presentations using commutation and an integer certificate |
| [42–44](paper.pdf#page=42) | Exact optimum with 52 required centers and no repeats under purity |
| [45–46](paper.pdf#page=45) | Distance obstruction, local logical coordinates and reduction |
| [47–48](paper.pdf#page=47) | Optimal rates with retained checks and linked subdivisions |
| [49–50](paper.pdf#page=49) | Exact choice of logical axes, Brisbane cells and five-cell example |
| [51](paper.pdf#page=51) | Prior work on finite design, concatenation and hardware |
| [52–53](paper.pdf#page=52) | Square and heavy-hex placements, scheduling and resources |
| [54–57](paper.pdf#page=54) | Decoder, circuit distance, sufficient noise condition and finite failure bounds |
| [58–59](paper.pdf#page=58) | Earlier finite checks on products, cuts and twists |
| [60–64](paper.pdf#page=60) | Scope, reproducibility, research roles and bibliography |

The manuscript is a proposal for review. Its proofs have not been independently refereed or formalized in Lean. The accompanying computations concern finite identities and counterexamples. They establish no asymptotic claim by extrapolation.

## Reproduce the finite checks

Run the following from the repository root with Python 3.10 or later. Only the standard library is needed. The recorded files were generated with CPython 3.12.

```sh
cd papers/stabilizer-products
python3 check.py --check data
python3 cut_test.py --check data
python3 width.py --check data
python3 hardware.py --check data
python3 brisbane.py --check data
python3 anchors.py --check data
python3 extensions.py --check data
```

The [driver](check.py) runs the original tests and the [extended checks](extended_checks.py). It regenerates nine files in memory, compares each with the tracked bytes and exits with an error on any mismatch. To write results to a separate directory, run `python3 check.py --write reproduced`. The program uses explicit checks even under `python3 -O`. It performs no network requests.

The [single-host tests](cut_test.py) compare two enumerations on all labeled hosts up to four vertices, test the five-vertex classification, certify a 144-site toric witness, and check twisted incidences. Use `python3 cut_test.py --demo` for the printed five-site example. The full command regenerates and compares three additional files. The function `optimum(G, r, d, css=False)` is an exhaustive solver for tiny instances with graphs represented by adjacency bitmasks.

The [width solver](width.py) uses a moving window and bit sets to compute both optimum values on narrow orders. The function `sweep(graph, r, d, css=False, width_limit=3)` returns the optimum, largest window, largest number of states retained after forgetting and number of cached transfers. Vertex order is the supplied numbering. Even an easy graph can have a wide order. It reads `hosts.csv` in the verification run for comparison with the two earlier methods. The underlying sweep does not use those answers. The test includes a 1,000-site path and 100 connected four-site stars.

The [hardware checks](hardware.py) reconstruct the graphs, verify placements and CSS matrices, generate the CNOT layers, and propagate every single-location Pauli in a memory with a perfect final syndrome. The distance-three calculations also use a forward simulator and two joint pair counts. The decoder uses minimum numbers of sector edges, resolving logical-bit ties to zero for the pair calculation. The implementation tabulates weights up to two and computes the shortest odd-label walk. It does not provide a streaming decoder. The sufficient noise condition uses an analytic path count.

Run the generators without `-O` to retain assertions. To regenerate the new tables in a separate directory, create that directory, run `cut_test.py --write` with that directory first to supply `hosts.csv`, then use `width.py --write` and `hardware.py --write` with the same destination.

The [Brisbane tests](brisbane.py) check all three Pauli lists, both certificates and the matching and logical-coordinate constructions. The [center sweep](anchors.py) reconstructs the boundary exclusions and the four minimum costs. The [five-cell program](extensions.py) builds the larger example from the supplied data. Run these commands in the same directory so that the last two programs can import the first one.

### Applying the finite results to another graph

[brisbane.py](brisbane.py) also provides two functions for other instances. Use integer vertex labels. The following example realizes the four-hub cubic base in Figure 7.

```python
from brisbane import general_code, verify_matching, cover_matrix

vertices = range(16)
edges = {(i,i+1) for i in range(11)} | {(0,11)}
edges |= {(i+4*j,12+i) for i in range(4) for j in range(3)}
matching = {(i,i+1) for i in range(0,12,2)}
centers, columns = general_code(vertices, edges, matching)
verify_matching(vertices, edges, matching, 40, 18)
```

Each original vertex and each sorted edge pair indexes a physical site. For the returned pair `(x,z)`, bit `j` is the binary X or Z component of row `j` at that site. The bit order follows `centers`. The construction checks its graph assumptions. The verification checks rank, commutation, radius, single-error syndromes and the logical triples.

For an arbitrary host label the sites from zero to `n-1`. Call `cover_matrix(n, supports, tests)` with a list of allowed supports and a set of test pairs. It returns sorted pairs and columns, each giving an objective cost, an upper bound and a sparse list of row indices and coefficients. Require at least four units at each tested pair. To certify a lower bound on the cost use the integer inequality on page 37. The supplied tree is specific to Brisbane.

### Coupling data and clock model

[The source configuration](https://github.com/Qiskit/qiskit-ibm-runtime/blob/7a99d12423c21a34253342db5a3faf63ab0f8b6e/qiskit_ibm_runtime/fake_provider/backends/brisbane/conf_brisbane.json) is Qiskit IBM Runtime's archived `ibm_brisbane` version 1.1.79. The verifier constructs the undirected graph from row starts and connectors. Sorting both endpoints of the 144 original entries and sorting the list reproduces [brisbane.csv](data/brisbane.csv). The analysis ignores native gate direction, calibration, inactive couplers, leakage, crosstalk and hardware-specific operation durations. The ideal heavy-hex family uses the [rustworkx convention](https://docs.rs/rustworkx-core/latest/src/rustworkx_core/generators/heavy_hex_graph.rs.html). Its side parameter is distinct from code distance.

One tick is a parallel preparation, CNOT or readout layer. A live site waiting in that layer receives one idle location. A clean relay is reset for each path and discarded after its return. The syndrome centers are active only during their own subround. The final syndrome is exact and outside the noisy location count. The probability column uses identical independent location rates, uniform nonidentity CNOT and idle Paulis, and flipped preparations or readout bits. A reported interval includes all possible contributions from three or more faults via a binomial tail. Decimal columns are rounded for display. Exact integer counts and the formula on page 57 determine the bounds.

### Data and conventions

Apart from the archived topology, the files contain deterministic mathematical examples and calculations. CSV files have a header, comma delimiters, and LF endings. A binary Pauli is stored as a nonnegative integer on $2n$ bits with the $X$ coordinates in the low $n$ bits and $Z$ coordinates in the next $n$. Bit zero indexes the first qubit. Phases do not affect any test.

| File | Interpretation |
| --- | --- |
| [hosts.csv](data/hosts.csv) | Both optima for all 75 labeled graphs on one through four vertices at radius one, for each target distance from one to the number of sites. Edge bit positions follow lexicographic order on unordered pairs starting at vertex zero. |
| [five.csv](data/five.csv) | Each of the 1,024 labeled five-site hosts, with edge mask as above, number of edges, presence of a full ball, distinct four-site balls and the exact optimum at distance three. |
| [twists.csv](data/twists.csv) | Cycle length, sign and offset for the one twisted incidence of the four-vertex complete graph with its last vertex row omitted, active sites, dimension and the two minimum pure logical weights. |
| [path.csv](data/path.csv) | Histogram over all 7,846 isotropic subspaces on the four-site path generated by radius-one Paulis. Ranks are the stabilizer dimension and the dimension of the sum of full-ball centralizers. The two middle balls contain the end balls. Enumeration starts with the zero space and adjoins every independent commuting local Pauli, deduplicating by reduced row echelon form. |
| [instances.jsonl](data/instances.jsonl) | The 300 cycle inputs. Each line contains a case ID, cycle length, radius, ordered qubit locations, generating Pauli integers and their centers. Vertex numbers start at zero. Shortest incidence paths are unique at the chosen radii. |
| [cycles.csv](data/cycles.csv) | One row per cycle input. Region sizes and ranks use the actual paths. The edge columns count nonzero matrices and the singular ones among them. The last column counts nonzero adjustments for a chosen basis and solving order. It is basis dependent. |
| [deletions.csv](data/deletions.csv) | One row per subset of eight Shor checks. The removal mask uses six adjacent $ZZ$ pairs within the three triples, followed by two weight-six $X$ rows on successive pairs of triples. The two costs are the sum of restricted syndrome ranks and twice the sum of affected sites over small regions, counting multiplicity. The small, projected and survivor ranks are the dimensions before projection, after projection off the large regions and after imposing the missing syndromes on each small region. |
| [torus.csv](data/torus.csv) | Two negative controls on square toric codes of side four and five. Radius-one singleton regions in the Tanner graph fail the required inclusion at girth four. The expected value of the last column is false. |
| [products.csv](data/products.csv) | All 362 first matrices with 2–4 columns, unordered independent nonzero rows, positive nullity, at least one row and no zero column. Rows are space-separated decimal bitmasks. The second matrix has successive adjacent-pair parity checks on three bits, or four when the first matrix has three columns. Distances are minimum logical weights for the indicated Pauli types. |
| [partitions.csv](data/partitions.csv) | Counts of space–partition pairs on the four-site path and cycle. An excluded pair has an asymmetric crossing matrix. Among admissible pairs, `strict_region` counts those with at least one routed region strictly smaller than its radius-one neighborhood. |
| [shor_blocks.csv](data/shor_blocks.csv) | One row for each of 448 choices of side length, common cut position and retained $X$ checks. Bit $i$ of `kept_x_mask` retains the check on rows $i,i+1$, starting at zero. The rank columns follow the nine-qubit file. The final column is the right side of (8). |
| [product_pairs.csv](data/product_pairs.csv) | Histogram for the full $362 \times 362$ set of ordered pairs. The first six columns give the matrix sizes, logical dimension and $X$ distance. The last two give the $Z$ distance and the number of pairs. These pairs include the 362 repetition examples in [products.csv](data/products.csv). |

The cycle sampler uses seed `22122026` with Python's `random.Random`. For case $j=0,\ldots,299$ it uses radius $r=1+(j\bmod 2)$ and length $4r+1+(j\bmod 4)$. Each vertex has one to three qubits. Of $8n$ candidate draws it retains nonzero Paulis supported in the chosen ball and commuting with the previously retained list. Dependencies are allowed. The recorded inputs allow inspection independently of random-number generator versions.

#### Width and hardware files

| File | Contents |
| --- | --- |
| [width.csv](data/width.csv) | Exact path sweeps on 101 small host–distance pairs per class, four path tests and a chain of stars. |
| [brisbane.csv](data/brisbane.csv) | Undirected couplers with original labels and smaller endpoint first. |
| [brisbane49.csv](data/brisbane49.csv) | The 78 rows from the matching tables including the two fixed leaves. Column one gives the center, column two the Pauli string on labels 0 through 126. |
| [brisbane50.csv](data/brisbane50.csv) | The 77 independent generators including the single fixed leaf. The same row convention applies. |
| [brisbane51.csv](data/brisbane51.csv) | The 76 independent rows on all 127 sites. The 381 single-qubit Pauli syndromes are distinct and nonzero. |
| [star.json](data/star.json) | Sparse dual multipliers at 44 leaves, split variables and 441 rows evaluated using the local tests on pages 40–42. |
| [cover.json](data/cover.json) | Integer dual vectors at 22 leaves and the intervening splits. Pair and column order appear on page 39. The cost-67 feasible cover is embedded in the verifier. |
| [placements.csv](data/placements.csv) | Five-site blocks inside two-balls. The first field is the ideal side or Brisbane. A center need not be a member. |
| [blocks.csv](data/blocks.csv) | Saturating assignments for larger Brisbane blocks. Sort sites in each block to assign matrix columns. Length 31 has two alternative component codes. |
| [schedule.csv](data/schedule.csv) | Full distance-three clock schedules. CX lists control then target. PX and PZ prepare positive eigenstates. MX and MZ read them out. I denotes a waiting live wire. |
| [circuits.csv](data/circuits.csv) | Resource columns through idle count are per round. Locations, Pauli cases and sector edge counts cover all noisy rounds with perfect closure. |
| [pairs.csv](data/pairs.csv) | Exact bad-ticket and total-ticket counts with numerical lower and upper expressions for four independent location rates. |

### Interpreting the extended checks

**Routed regions.** For each graph, enumerate the phase-free isotropic spaces that have radius-one generators. Greedily select a local basis in increasing integer order and use the least eligible center for each generator. With one such choice per space, all 15 vertex partitions are tested. Of 362,640 pairs, 73,864 fail the crossing hypothesis on the cycle. The remaining 288,776 satisfy the local inclusion and the distance bound whenever $k>0$. The negative control on the four-by-four torus also has a direct enumeration of the local Paulis.

**Deletions.** For each $p$ in $\{5,7\}$ the generalized Shor code has $p$ rows of length $p$, adjacent $ZZ$ checks in each row and $X$ checks on successive pairs of rows. Retain any subset of the $p-1$ checks of type $X$. Put the $u$ rows they touch in a single fiber when $u>0$. Split every other row into two fibers at a common position $1\le c<p$. Keep exactly the $ZZ$ checks within fibers. Each fiber is a separate vertex of an edgeless auxiliary graph, so all retained paths have length zero. The program compares two elimination procedures on every case.

| Physical qubits | Cases | Cases with right side of (8) below physical size | Minimum right side |
| ---: | ---: | ---: | ---: |
| 9 | 256 | 0 | 9 |
| 25 | 64 | 52 | 20 |
| 49 | 384 | 336 | 28 |

The first line uses all deletion masks on the original Tanner graph. The last two lines use $(p-1)2^{p-1}$ choices each. The 388 improvements over the trivial bound $k\le n$ still leave slack since all three codes encode one logical qubit. See [the rank calculation](REVIEW.md#4-deletion-can-reduce-the-distance).

**Products.** Both factors now range over the same list of 362 matrices. The extended calculation uses column-major indexing, forms both check matrices and searches each Pauli type by increasing weight. A candidate must have zero syndrome and lie outside the corresponding stabilizer span. The program fails if no logical is found by weight four. It verifies $(d_X,d_Z)=(d_2,d_1)$ on 131,044 ordered pairs, with unequal distances in 69,074. Both kernels have dimension greater than one in 1,681 pairs.

### Rebuild the paper

Use a TeX Live installation with pdfLaTeX, BibTeX, Latin Modern, the AMS packages, mathtools, microtype, booktabs, TikZ, fancyhdr, titlesec, enumitem, embedfile and hyperref. From this directory run

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
bibtex paper
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```

The figures are drawn in the source. Pagination can vary with fonts and TeX versions. The build reads the eight Python source files and twenty-four tracked data files as attachments. It does not execute Python. Some browser PDF viewers hide attachments. In a reader with an attachments panel, extract all 32 files. Remove the final `.txt` from the eight program names, put the twenty-four CSV, JSON and JSONL files in `data/`, and run all seven commands above from the programs' directory.
