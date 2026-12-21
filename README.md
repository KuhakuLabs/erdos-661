# A lower bound for distinct distances between two planar point sets

[![DOI](https://zenodo.org/badge/github/1502144561.svg)](https://doi.org/10.5281/zenodo.25441735)

**Takuma Hasegawa** · [Paper (PDF)](paper/erdos661.pdf) · [TeX source](paper/erdos661.tex) · [Reading guide](proofs/README.md)

This preprint proposes a negative answer to [Erdős problem 661](https://www.erdosproblems.com/661). The proof has not undergone external peer review.

For disjoint sets $A,B\subset\mathbb{R}^2$ of $n$ points each, let $D(A,B)$ count the distinct distances among all pairs in $A\times B$. Erdős asked whether the minimum of $D(A,B)$ is $o\left(\frac{n}{\sqrt{\log n}}\right)$ as $n\to\infty$.

Theorem 1.1 states that there is an absolute constant $c>0$ such that for every $n\ge 2$ and every such pair of sets,

```math
D(A,B) \ge c\,\frac{n}{\sqrt{\log n}}.
```

Splitting any set of $2n$ planar points into equal halves gives the same lower bound for the number of distinct distances in that set.

## Reading the paper

Section 1.1 outlines the proof. Section 12.1 uses Corollary A.2 on repeated displacements.

The [main text without appendices](paper/bipartite-distances.pdf) cites this result as Corollary 1.2 of [*Projected differences and repeated displacements in the plane*](paper/projected-displacements.pdf). The reading guide calls the geometric paper Part I and the main text Part II.

## Reproduce the checks

[661.lean](lean4/661.lean) adapts the [Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/ErdosProblems/661.lean). It proves the balanced split inequality, the grid upper bound and Lenz's four-dimensional construction unconditionally. [SumTwoSquares.lean](lean4/SumTwoSquares.lean) proves the counting estimate used for the grid.

The negative answers to both little-$o$ questions use the same [three hypotheses](proofs/README.md#what-lean-checks) as [`lowerBound` and `negativeAnswer`](lean4/HeightBridge.lean). Lean does not prove `HistoryInput`, `HighMultiplicity` or `GeometryInput`.

With Nix flakes enabled, run the finite examples and check all seven Lean modules from the repository root.

```sh
nix develop "path:$PWD#paper" -c python3 scripts/check.py
nix develop "path:$PWD" -c sh lean4/check.sh
```

Python checks finite examples of the label cut, projected pair count and displacement count. The 3,206 cases counted as `failures` show how reweighting can invalidate the original label bound. All 19,980 tests of the [corrected cut](proofs/README.md#two-checks-on-the-hypotheses) pass.

## Rebuild the PDFs

All three PDFs use the same TeX source. Run these commands from the repository root to build them in a temporary directory.

```sh
build_dir=$(mktemp -d)
nix develop "path:$PWD#paper" -c latexmk -pdf -interaction=nonstopmode \
    -halt-on-error -outdir="$build_dir" paper/erdos661.tex
nix develop "path:$PWD#paper" -c latexmk -pdf -jobname=projected-displacements \
    '-usepretex=\def\GeometryOnly{1}' -interaction=nonstopmode \
    -halt-on-error -outdir="$build_dir" paper/erdos661.tex
nix develop "path:$PWD#paper" -c latexmk -pdf -jobname=bipartite-distances \
    '-usepretex=\def\MainOnly{1}' -interaction=nonstopmode \
    -halt-on-error -outdir="$build_dir" paper/erdos661.tex
echo "$build_dir"
```

[Citation metadata](CITATION.cff) · [Apache License 2.0](LICENSE)
