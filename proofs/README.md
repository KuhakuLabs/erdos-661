# Reading the proposed proof

[Combined draft](../paper/erdos661.pdf) · [Source](../paper/erdos661.tex) · [Reproduce the checks](../README.md#reproduce-the-checks)

Section numbers below refer to [Part II](../paper/bipartite-distances.pdf)
and the main text of the combined draft. [Part I](../paper/projected-displacements.pdf)
supplies the estimate used in §12.1 as Corollary 1.2 (Corollary A.2 in
the combined draft).

Start with the record comparison (R) in §1 and the two cases in §§13.5–6.
There are $n$ points of each colour, $N=2n$ points in all, and $k$ squared
distances between colours. Write $L=\log N$ and $t=n/k$.
The contradiction concerns the same set of edges. Arithmetic limits how many of
them can have a displacement from a short list. Geometry forces such a list to
cover more than half the edges when the squared length and the projected
difference take few joint values and the fibre, curve and density bounds
of §12.1 hold. The histories in §§8–11 supply a projection
with the required properties.

## How the sections fit together

* **§§1–3** choose a sequence of extremal configurations and introduce the
  two sampling laws. Under the first law an edge is uniform. Under the
  second, sample a uniform edge and then a second edge of the same length
  uniformly, allowing repetition.
* **§§4–6** bound the probability of repeated displacements. Section 5
  needs the correction in (R). Section 13.4 applies the estimate for
  $dH/L\to\infty$ from §6 to selected subsets.
* **§§7–9** use Lemma 7.1 twice. Section 7.4 applies it to the whole
  configuration before conditioning on a history. Section 9.8 supplies
  its hypotheses again on a smaller graph.
* **§§10–11** use the stopped version of the local prediction lemma in §8.5
  after §10.2 checks the bound on the logarithm of the motion count.
  The resulting information estimate yields short lists of readings.
* **§§12–13** use those lists to compare one-coordinate and two-coordinate
  partitions. Section 13.2 repeats the independent test in Lemma 9.2 for
  the restricted seven-role law. Section 13.3 obtains the curve bound on
  $D_j$ directly from (2.3).

## What Lean checks

[661.lean](../lean4/661.lean) adapts the
[Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/ErdosProblems/661.lean)
without requiring that repository. In the `Erdos661` namespace, `erdos_661` and
`erdos_661.variants.little_o_distinct_distances` state the two questions as propositions.
The second would imply the first by the one-set grid upper bound. This implication,
the grid and split bounds, and the four-dimensional Lenz construction are
unconditional. The two `negativeAnswer` theorems use the three hypotheses below.
The check script prints the types and axioms of these results.

[ClosingSequence](../lean4/ClosingSequence.lean) uses the same minimum for disjoint
sets in the real plane with $n$ points **each**, as verified by `minimalCrossDistances_plane`.
It proves attainment, extracts records, transfers the subset comparison, chooses
a moving threshold and derives a contradiction in each branch under explicit
hypotheses. The moving threshold uses the largest successful index up to the
current index, so it requires no monotonicity in the threshold parameter.

[HeightBridge](../lean4/HeightBridge.lean) proves the **conditional** theorems
`lowerBound` and `negativeAnswer`. The first gives a uniform positive constant
for $n\ge2$. The second negates the little-$o$ assertion in problem 661.
Both take the following three hypotheses. Their justification remains on paper.

1. **`HistoryInput` (§§13.1–3, 13.5–6).** For every sequence of real
   records with $n,t/\sqrt L\to\infty$, construct a finite subprobability
   law per term from ordinary
   nonblank first outputs. For a fixed natural number $r$, if the mass with
   $A_0\ge L/(r+1)$ exceeds $1/(r+1)$ infinitely often, supply the first
   branch on a strictly increasing subsequence of those indices. This includes a
   balanced restriction and a graph retaining a fixed positive fraction
   of its edges after the common deletion. The extracted records must have the
   same sizes as the corresponding real records. Their coordinates may differ.
   For every sequence $r_i\to\infty$ with tail mass tending to zero,
   supply the restarted trials. The path losses are $Y_j$, $\log(N/|D_j|)$
   and $B_j^*$, with rarity $A_j$. Charge the prefix error in (13.4) once.
   Fix the trials and $\rho>0$ before selecting times. Eventually the mass
   reaching $Y_m\ge10v$ must be at least $2\rho$ and the mass failing
   `Accurate` at most $\rho$. Each rule selecting mass at least $\rho$
   eventually may have its own graph sequence, at scale $v/2$, with log size
   at least $L-12v$ and edge displacement multiplicities below $e^{L-13v}$.
   These extractions stop before applying §12.1.
2. **`HighMultiplicity` (§§6.1–3, 13.4).** For balanced disjoint algebraic
   configurations with $n,t/\sqrt L,dH/L\to\infty$, the comparison (13.6)
   with fixed positive constant, and $0\le u=o(L)$, assume
   $\alpha^6L\le K(u+\log L)$ eventually for some fixed $K>0$.
   Here $\alpha$ is the probability that an ordered pair drawn uniformly
   from **all** points, with replacement, has displacement multiplicity
   at least $2ne^{-u}$. Given any fixed $\rho>0$, Lean sets $u=|v'|+|\log(8/\rho)|$ and splits the
   count at this threshold. For $v'=o(L)$, every list of at most $2ne^{v'}$
   displacements eventually covers at most a fraction $\rho$ of the
   **red-to-blue** edges, uniformly over the lists. This gives `LocalHeightEstimate`.
3. **`GeometryInput` (Part I, used in §12.1).** For every `TestSequence`, assume an eventual
   decomposition `Split` of all ordered edge pairs with the same squared
   length and projected difference. [ProjectedBridge](../lean4/ProjectedBridge.lean)
   restricts this count to rare edges and uses [ProjectedCount](../lean4/ProjectedCount.lean)
   to derive `ProjectedPairsEstimate`. Multiplicity equal to the threshold
   counts as frequent. The incidence argument constructing the decomposition
   remains on paper.

The Lean test retains the bound on the number of blue neighbours of a red
point at each fixed distance and a separate cap on every red fibre.
Part I needs no such neighbour bound. It uses $\sum_s a_s^2\le m^2 e^{-v}$,
where $m$ counts all sites and $a_s$ counts the red sites mapped to $s$.
The Lean cap $a_s\le me^{-v}$ implies this since $\sum_s a_s\le m$.
The new decomposition can take `Split.heavy` empty. Lean verifies the
conditional counting argument under its existing hypotheses. The stronger
energy estimate and its applications in Part I remain unformalized.

The first two hypotheses use the same function on pairs of finite point sets.
For the intended interpretation, normalize the first two points in lexicographic
order to $0,1$ on each nonempty balanced disjoint algebraic configuration,
then multiply the resulting field degree by its own collision height (2.4).
Use the original degree if the height calculation passes to an extension.
Set the function to zero elsewhere.

## Two checks on the hypotheses

* **Affine intersections (§§7 and 12).** On $x^2+y^2-z^2=1$, the lines
  $x=1,\ y=z$ and $x=-1,\ y=z$ are parallel. They meet at infinity.
  This illustrates the warning in [Mathialagan, Remark 5.12](https://arxiv.org/pdf/1912.01883#page=17) about counting affine intersections.
* **Label probabilities (§9.8).** Colour the left side of a unit square red
  and the right side blue. The squared lengths 1 and 2 each occur twice.
  Reweight equal-length pairs by 1 and 3 respectively and normalize.
  The density is at most $3/2$, yet the first label has mass $1/4<1/n$.
  Cutting labels of **actual** mass below $e^{-u}/n$ costs at most
  $ke^{-u}/n$. [LabelScreen](../lean4/LabelScreen.lean) checks this
  counting step. In the [finite test](../scripts/check_label_screen.py),
  3,206 of 3,996 weight assignments violate the unadjusted lower bound.
  All 19,980 tests of the cut pass.
