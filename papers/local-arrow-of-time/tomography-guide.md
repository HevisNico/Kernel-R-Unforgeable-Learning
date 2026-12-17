# Testing time reversal with one measurement setting

[Paper, pp. 45–47](tomography.pdf#page=45) · [Python module](choi_bounds.py) · [Checks](check_tomography.py) · [Example output](tomography.txt)

The tool estimates bounds on the base-two relative entropy per site between the normalized Choi state of a device and its swapped transpose. For a unital device this compares the channel and its adjoint. This quantity is dimensionless. Converting it to dissipated heat would require a physical theory of the controls and reservoirs.

## Run the synthetic experiment

Python 3.10+ and NumPy suffice. From this directory run

```sh
python3 choi_bounds.py --demo
python3 check_tomography.py
```

Four isolated triangles produce 4,096 independent shots. The random seed is 126. Qubits undergo one cyclic permutation or a copy, then a common random Pauli per triangle in the masked runs. Finally each qubit depolarizes with Bloch shrinkage 0.8. The following are **synthetic** results. Each confidence level applies separately to its specified experiment.

| Device | Single-site process data | Exact divergence in bits per site | 95% lower confidence bound |
| --- | --- | ---: | ---: |
| Masked cycle | Complete reset | 1.022784 | 0.073400 |
| Masked copy | Complete reset | 0 | 0 |
| Bare cycle | Complete reset | 2.452478 | 0.118379 |
| Bare copy | Noisy identity | 0 | 0 |

For the masked cycle a two-site parity on the input reference correlates with the shifted parity on the output. The opposite ordering has zero mean. The common Pauli changes each of the two measured signs in the same way, so it cancels in their product. A single measured sign does not have this property. The bound is intentionally conservative. A zero lower bound does not establish reversibility.

## Protocol for one triangle

1. Label the vertices 0, 1, 2. Fix the two supports [0,1] and [1,2], and the confidence level, before collecting data. For several simultaneous triangles choose one comparison per triangle. The input cones for different comparisons must be disjoint.
2. On each shot prepare three fresh Bell pairs. Keep the references and apply the device to the other halves. For the demo circuit route the input at site i to i+1 modulo three, draw one fresh uniform Pauli shared within the triangle, then apply independent depolarization. For the control keep the original routing. The phase component of the random Pauli is essential to the quantum reset property.
3. Read all references and outputs in the computational basis. For this single Z measurement setting there is a simpler, equivalent experiment. Sample independent uniform input bits, prepare their basis states and use the sampled bits as the reference entries. Measuring the untouched Bell halves first gives precisely that ensemble. This equivalence applies to the Z statistics only. It cannot certify the full local quantum channel.
4. Save one row per independent shot. Include all shots and set the input orientation in advance. Readout errors, imperfect probes, drift and common noise across shots or distant parts can invalidate the interpretation. The confidence interval covers sampling randomness under the stated model. Repeating the same shot file does not create independent data.

The following code generates correctly formatted test inputs. Replace the simulated rows by the experimental rows when available.

```python
import csv
import json
from choi_bounds import synthetic

shots, setup = synthetic(copies=1)
with open("shots.csv", "w", newline="") as out:
    table = csv.writer(out)
    table.writerow(["A0", "A1", "A2", "B0", "B1", "B2"])
    table.writerows(shots)
with open("setup.json", "w") as out:
    json.dump(setup, out)
```

```sh
python3 choi_bounds.py --shots shots.csv --setup setup.json
```

The shot file has all references first, then all outputs, with entries 0 and 1. The setup file for one masked triangle reads

```json
{"edges":[[0,1],[1,2],[2,0]], "radius":1,
 "pairs":[[[0,1],[1,2]]], "alpha":0.05}
```

The radius must upper-bound the actual circuit cones, including all shared ancillary causes. The function checks the supplied graph and rejects overlap between comparisons. It cannot infer whether a graph or a radius supplied by the experimenter is correct. The Z witness does not require the noise strength or depolarization as a model.

## If full local Choi estimates are available

For the interval from Proposition 5 assume independent final depolarization at a known common shrinkage, and a valid finite cone radius. Partition the graph into small parts, preferably with a small interior loss. Supply one normalized matrix per part and simultaneous full trace-norm error radii. For a tuple of length w the matrix has shape (4**w, 4**w). The basis order is the tuple's w reference qubits then its w output qubits, most significant bit first. For example, the following verifies the interval on one noisily transmitted qubit.

```python
import numpy as np
from choi_bounds import panel_bounds

bell = np.array([1., 0., 0., 1.]) / np.sqrt(2)
J = .8 * np.outer(bell, bell) + .2 * np.eye(4) / 4
print(panel_bounds(n=1, edges=[], radius=0, eta=.8,
                   panels={(0,): J}, radii={(0,): 0.0}))
```

Supply rigorous simultaneous radii for estimated states. Omitting them means exact panels. The matrix calculation uses floating point, without certified rounding. Poor conditioning can make the interval wide. The raw local term alone need not be positive or equal to the full divergence. The reported endpoints include the omitted boundary, and the estimator clips eigenvalues only for the logarithm.

## Interpretation for experimental use

A single triangle tests the finite effect. For a scaling claim one would need a graph sequence, growing test widths, controlled light cones and an operational coding experiment. The scripts provide no evidence that a laboratory has already performed these tests.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
