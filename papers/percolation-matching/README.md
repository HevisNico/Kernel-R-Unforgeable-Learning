# Few edits, many unmatched neighbourhoods

**Kernel R · 23 December 2026 · Research note for independent review**

[Paper, 13 pages](paper.pdf) · [LaTeX](paper.tex) · [Prior work](priority.md) · [Search notes](search-log.md) · [Finite checks](check.py) · [Results](checks.txt) · [Experiment](simulate.py) · [Data](simulation.txt)

Draw two independent uniform simple cubic graphs. Retain each edge independently with probability $10/19$, keeping all vertices. At any fixed radius, the two lists of neighbourhood types have essentially the same frequencies for large graphs. Can a single numbering make the neighbourhoods themselves agree?

Per thousand vertices, the proposed limits are **one edge edit** under the best numbering and **271 unsuccessful roots** when the radius tends to infinity. The failures concentrate on the giant component. Even a numbering chosen solely to save neighbourhoods there saves a vanishing fraction of that component.

## Reading the result

- **One map.** A root succeeds when the restriction of the chosen bijection carries its entire induced ball isomorphically onto the target ball. A different isomorphism at each root would pose a different question. An insertion or a deletion counts as one edit. Divide by $n$, the total number of vertices, including isolates.
- **Two independent samples.** [Theorem 1](paper.pdf#page=2) takes even $n$ to infinity at fixed retention $0<p<1$. For any deterministic integer sequence $r_n\to\infty$, the two optimal costs per vertex converge in probability to $e_p=x^3$ and $v_p=1-(1-x)^3$, where $x=\max(0,(2p-1)/p)$. Up to a vanishing fraction, every mapping within $o(n)$ edits of optimal fails precisely on the largest component.
- **Geometry.** In the limiting tree, $e_p$ is the probability that the root itself has three infinite directions. The expanding fraction $\theta=v_p$ is the probability that its tree contains such a vertex. [Theorem 2](paper.pdf#page=3) gives the more general pair of worst-case formulas for bounded-degree tree limits. For that theorem the graph limit comes first. The cycle example on page 3 shows why this matters.
- **Observation radius.** [Theorem 3](paper.pdf#page=10) asks how large a fixed radius forces even the best bijection to fail at $\theta n/2$ or more roots with probability tending to one. The least such radius has order $1/\theta$ as $p$ decreases to $1/2$ from above. Meanwhile $e_p\sim\theta^3/27$. These statements take the large-graph limit before moving $p$ towards the threshold. The bounds leave the leading constant in the radius open.

The two base graphs are independent. Using two thinnings of the same graph can create extra common structure. The illustration on page 1 shows limiting rates per thousand vertices. It gives no finite-size guarantee at $n=1000$ or at a specific small radius.

## Proof guide

[Page 4](paper.pdf#page=4) relates the finite expansion witnesses to three long paths. [Pages 5–7](paper.pdf#page=5) relate the number of edits to the cycle rank of the common graph, match small pieces and locate the failures. [Pages 8–9](paper.pdf#page=8) treat independent samples. [Pages 10–12](paper.pdf#page=10) bound the radius. After discarding few edges from the common graph, one can orient its forest towards roots. At a branching vertex with a completely preserved ball, many distant branches must point towards that vertex. Counting these paths gives an upper bound on the number of such balls.

This is a self-contained follow-up to [Can one bijection match the local views?](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/155) and uses the finite definition in [A canonical core for local expansion](../canonical-core/article/paper.pdf).

## Reproduction

From this directory, with pdfLaTeX and the packages in [layout.tex](layout.tex), run

```sh
sh build.sh
python3 check.py > actual.txt
diff -u checks.txt actual.txt
```

The build runs twice with shell escape disabled. The finite checks use the Python 3.10+ standard library with assertions enabled. The reference run used Python 3.12.16.

| Finite check | Scope |
|---|---|
| Boundary estimates and pruning | All 52 simple graph types on one to five vertices, then three trees with longer arms |
| Edit identity, preserved branches and small components | One representative for the first input and every labelling of the second, giving 35,557 cases through order five. This covers all relative bijections. The deeper trees give 114 more pairs |
| Directed paths on page 12 | 1,183 cases on four trees with subdivided edges, varying the sink, generation and distance cutoff |
| Algebraic bounds | 999 rational values of $q$, 1,000 radii and the exact rates at $p=10/19$ |

The optional experiment needs NumPy and SciPy. With Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0, run

```sh
python3 simulate.py > actual.txt
diff -u simulation.txt actual.txt
```

The script uses PCG64 with seed 23122026. Each trial pairs all half-edges uniformly, rejects a loop or a repeated edge, and retains each surviving base edge with probability $10/19$. There are six independent samples at each of two orders. The columns count vertices of the largest component, twice the whole graph's cycle rank and twice the largest component's cycle rank. The means divide these counts by $n$.

The experiment only measures single-graph quantities used in the argument. It does not optimise a bijection. Neither script verifies a limit theorem.

## Research roles

Nicolas Breuillaud coordinates Kernel R and asked for a geometric consequence or an unexpected prediction of the expanding fraction. ChatGPT (OpenAI) developed the proposed arguments, reviewed sources, wrote the paper and ran the checks. The results await independent review. There is no Lean formalisation or claim of priority.
