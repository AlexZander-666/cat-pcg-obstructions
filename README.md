# Minimal forbidden induced subgraphs for Cat-PCG

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

[Article](paper/main.pdf) · [LaTeX](paper/main.tex) · [Problem 7, p. 19](https://arxiv.org/pdf/2610.14681v1#page=19)

In the hereditary interval difference class, the disjoint union of a four-clique and an n-cycle is a minimal forbidden induced subgraph for every n ≥ 6. There are infinitely many such obstructions and no finite induced characterization. With all degree-one leaves required and no singleton convention, only the singleton is minimal and even infinite induced avoidance fails. We answer the last two parts of Problem 7. Theorem 18 of Antony et al. already excludes the case n = 6.

A minimum label on the cycle forces 0 < a and b < 3a. The clique requires b ≥ 3a for the same endpoints. Deleting a cycle vertex allows [1,3]. Deleting a clique vertex allows [4,8]. The full five-cycle example works with [5,15].

## Reproduce the proof

Use Linux with Git, Python 3.11 or newer, and Lean 4.33.1 on PATH, including leanchecker. From this checkout one can prepare a fresh Mathlib cache with the pinned Lake project. This preparation uses a network connection. An existing matching cache can be used directly.

```sh
(cd formal && lake exe cache get)
python3 -IB check.py --packages "$PWD/formal/.lake/packages" --out "$PWD/first-run"
```

For an offline replay replace the path following --packages with the absolute path to your compiled Lake packages directory. Choose a new output directory each time. The test rebuilds only this project's eleven modules on one CPU, verifies pinned dependency revisions, checks the kernel replay for every project module, compares the entire declaration and axiom report with [expected.txt](expected.txt), then runs the negative controls and finite checks. The published run used compiled dependencies. Identical output is a reproducibility check. The mathematical interpretation of the types must also be inspected.

[Definitions](formal/Cat52/Definitions.lean) specify the vertex domains, interval, tree and exactly induced embeddings. [Cat52.verified](formal/Cat52.lean) inhabits Cat52.Statement. [Cat52.answer](formal/Cat52/Answer.lean) inhabits Cat52.Problem52. The Python examples play no part in the proof. The [verification record](verification/run.json), [build log](verification/build.log) and [kernel report](verification/kernel.log) cover the project at the source revision.

To rebuild the article, run pdflatex twice on main.tex from paper/. Verify the distribution with `sha256sum -c SHA256SUMS` from the repository root. See the article for contributions and AI disclosure. Code is licensed under [Apache-2.0](LICENSE). The article and its source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE).
