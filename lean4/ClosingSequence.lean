/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
Adapted from FormalConjectures/ErdosProblems/661.lean.
The distance definitions specialize to the real plane. The lemmas below
reduce the asymptotic statement to three explicit hypotheses.
No geometric exclusion is assumed in the record extraction.
-/
open Filter Finset

noncomputable section
namespace ClosingSequence

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def crossDistanceSet (A B : Finset Plane) : Finset ℝ :=
  (A ×ˢ B).image fun p : Plane × Plane => dist p.1 p.2

def minimalCrossDistances (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A B : Finset Plane, #A = n ∧ #B = n ∧ Disjoint A B ∧
    #(crossDistanceSet A B) = m}

theorem minimumAttained (n : ℕ) :
    ∃ A B : Finset Plane, #A = n ∧ #B = n ∧ Disjoint A B ∧
    #(crossDistanceSet A B) = minimalCrossDistances n := by
  refine Nat.sInf_mem (s := {m : ℕ | ∃ A B : Finset Plane, #A = n ∧ #B = n ∧ Disjoint A B ∧
    #(crossDistanceSet A B) = m}) ?_
  obtain ⟨P,hP⟩ := Infinite.exists_subset_card_eq Plane (2*n)
  obtain ⟨A,ha,hA⟩ := Finset.exists_subset_card_eq (show n ≤ #P by omega)
  have hB : #(P \ A) = n := by rw [card_sdiff_of_subset ha]; omega
  exact ⟨_,A,P \ A,hA,hB,Finset.disjoint_sdiff,rfl⟩

theorem minimumPositive {n : ℕ} (hn : 0 < n) : 0 < minimalCrossDistances n := by
  obtain ⟨A,B,hA,hB,_,hc⟩ := minimumAttained n
  obtain ⟨a,ha⟩ := card_pos.mp (hA.symm ▸ hn : 0 < #A)
  obtain ⟨b,hb⟩ := card_pos.mp (hB.symm ▸ hn : 0 < #B)
  rw [← hc, card_pos]
  exact ⟨_, mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩

def boardLog (n : ℕ) := Real.log (2 * n)
def correction (n : ℕ) := Real.exp (-(Real.log (3 * boardLog n))⁻¹)
def weight (n : ℕ) := Real.sqrt (boardLog n) * correction n
def score (n : ℕ) := n / ((minimalCrossDistances n : ℝ) * weight n)

theorem boardLogHalf {n : ℕ} (hn : 0 < n) : 1/2 ≤ boardLog n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlo := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  unfold boardLog
  exact le_trans (by norm_num at hlo ⊢; linarith : (1:ℝ)/2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) (by linarith))

theorem correctionBounds {n : ℕ} (hn : 0 < n) :
    correction 1 ≤ correction n ∧ correction n ≤ 1 := by
  have hi := Real.log_pos (show 1 < 3 * boardLog 1 by
    linarith [boardLogHalf (n:=1) (by decide)])
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : boardLog 1 ≤ boardLog n := by
    unfold boardLog
    norm_num
    exact Real.log_le_log (by norm_num) (by linarith)
  have hlog : Real.log (3 * boardLog 1) ≤ Real.log (3 * boardLog n) :=
    Real.log_le_log (by linarith [boardLogHalf (n:=1) (by decide)]) (by linarith)
  unfold correction
  refine ⟨Real.exp_le_exp.mpr (neg_le_neg ?_), ?_⟩
  · simpa only [one_div] using one_div_le_one_div_of_le hi hlog
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (hi.le.trans hlog)))

theorem weightLower {n : ℕ} (hn : 0 < n) : correction 1 / 2 ≤ weight n := by
  have h := boardLogHalf hn
  have hroot : 1/2 ≤ Real.sqrt (boardLog n) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  unfold weight
  rw [div_eq_inv_mul]
  exact mul_le_mul (by simpa using hroot) (correctionBounds hn).1
    (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem weightPositive {n : ℕ} (hn : 0 < n) : 0 < weight n :=
  lt_of_lt_of_le (half_pos (Real.exp_pos _)) (weightLower hn)

/-- The global comparison entails its restriction to every balanced subrectangle. -/
structure RecordBoard where
  n : ℕ
  positive : 0 < n
  red : Finset Plane
  blue : Finset Plane
  countRed : #red = n
  countBlue : #blue = n
  separate : Disjoint red blue
  minimal : #(crossDistanceSet red blue) = minimalCrossDistances n
  record : ∀ m : ℕ, 0 < m → m ≤ n → score m ≤ score n

def RecordBoard.k (P : RecordBoard) := #(crossDistanceSet P.red P.blue)

theorem RecordBoard.comparison (P : RecordBoard) {m : ℕ} (hm : 0 < m)
    {A B : Finset Plane} (hA : A ⊆ P.red) (hB : B ⊆ P.blue)
    (hAm : #A = m) (hBm : #B = m) :
    (P.k:ℝ) * m * weight P.n ≤ (#(crossDistanceSet A B):ℝ) * P.n * weight m := by
  have hd : Disjoint A B := P.separate.mono hA hB
  have hk : minimalCrossDistances m ≤ #(crossDistanceSet A B) :=
    Nat.sInf_le ⟨A,B,hAm,hBm,hd,rfl⟩
  have hmn := card_le_card hA
  rw [hAm,P.countRed] at hmn
  have h := P.record m hm hmn
  have hn := P.positive
  have hpm : (0:ℝ) < minimalCrossDistances m := by exact_mod_cast minimumPositive hm
  have hpn : (0:ℝ) < minimalCrossDistances P.n := by exact_mod_cast minimumPositive hn
  unfold score at h
  rw [div_le_div_iff₀ (mul_pos hpm (weightPositive hm))
    (mul_pos hpn (weightPositive hn))] at h
  unfold k
  rw [P.minimal]
  calc
    _ = (m:ℝ) * (minimalCrossDistances P.n * weight P.n) := by ring
    _ ≤ _ := h
    _ = (minimalCrossDistances m:ℝ) * P.n * weight m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))
      (weightPositive hm).le

def RecordBoard.normalizedCount (P : RecordBoard) : ℝ :=
  P.n / ((P.k : ℝ) * Real.sqrt (boardLog P.n))

def LargeRecords (P : ℕ → RecordBoard) : Prop :=
  Tendsto (fun j => (P j).n) atTop atTop ∧
  Tendsto (fun j => (P j).normalizedCount) atTop atTop

theorem chooseRecord (hunb : ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < score n) (j : ℕ) :
    ∃ P : RecordBoard, j ≤ P.n ∧ (j:ℝ) ≤ P.normalizedCount := by
  have hc : 0 < correction 1 := Real.exp_pos _
  obtain ⟨n,hn,hs⟩ := hunb ((j:ℝ) / (correction 1 / 2))
  obtain ⟨m,hm,hmax⟩ := exists_max_image (Icc 1 n) score
    ⟨n, mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  have hmp : 0 < m := (mem_Icc.mp hm).1
  have hkm : (1:ℝ) ≤ minimalCrossDistances m := by
    exact_mod_cast minimumPositive hmp
  obtain ⟨A,B,hA,hB,hd,hk⟩ := minimumAttained m
  let P : RecordBoard := ⟨m,hmp,A,B,hA,hB,hd,hk,fun s hsp hsm =>
    hmax s (mem_Icc.mpr ⟨hsp,hsm.trans (mem_Icc.mp hm).2⟩)⟩
  have hr := hs.trans_le (hmax n (mem_Icc.mpr ⟨hn,le_rfl⟩))
  have hw := weightPositive hmp
  have hprod : correction 1 / 2 ≤ (minimalCrossDistances m:ℝ) * weight m :=
    (weightLower hmp).trans (le_mul_of_one_le_left hw.le hkm)
  have hhalf := half_pos hc
  unfold score at hr
  rw [div_lt_div_iff₀ hhalf (hhalf.trans_le hprod)] at hr
  have hj : (j:ℝ) < m :=
    lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg j)).trans_lt hr)
      hhalf.le
  refine ⟨P, by change j ≤ m; exact_mod_cast hj.le, ?_⟩
  change (j:ℝ) ≤ m / ((#(crossDistanceSet A B):ℝ) * Real.sqrt (boardLog m))
  rw [hk, le_div_iff₀ (mul_pos (by linarith) (Real.sqrt_pos.mpr (by
    linarith [boardLogHalf hmp])))]
  apply le_of_mul_le_mul_right _ hhalf
  have hcor : correction 1/2 ≤ correction m := by linarith [(correctionBounds hmp).1]
  calc
    _ ≤ (j:ℝ) * (minimalCrossDistances m * Real.sqrt (boardLog m)) * correction m :=
      mul_le_mul_of_nonneg_left hcor (by positivity)
    _ = (j:ℝ) * (minimalCrossDistances m * weight m) := by unfold weight; ring
    _ ≤ _ := hr.le

theorem recordsFromUnbounded
    (hunb : ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < score n) :
    ∃ P : ℕ → RecordBoard, LargeRecords P := by
  choose P hP using chooseRecord hunb
  exact ⟨P, tendsto_atTop_mono (fun j => (hP j).1) tendsto_id,
    tendsto_atTop_mono (fun j => (hP j).2) tendsto_natCast_atTop_atTop⟩

theorem weightUpper {n : ℕ} (hn : 2 ≤ n) :
    weight n ≤ 2 * Real.sqrt (Real.log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hlp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h : boardLog n ≤ (2 * Real.sqrt (Real.log n))^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    unfold boardLog
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (correctionBounds (n:=n) (by omega)).2).trans (Real.sqrt_le_iff.mpr ⟨by positivity,h⟩)

theorem lowerBoundOfNoLargeRecords
    (exclude : ∀ P : ℕ → RecordBoard, LargeRecords P → False) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n / Real.sqrt (Real.log n)) ≤ (minimalCrossDistances n : ℝ) := by
  have hb : ∃ C : ℝ, ∀ n : ℕ, 0 < n → score n ≤ C := by
    by_contra! hunb
    obtain ⟨P,hP⟩ := recordsFromUnbounded hunb
    exact exclude P hP
  obtain ⟨C,hC⟩ := hb
  let M := max C 1
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1/(2*M), by positivity, fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  have hk : (0:ℝ) < minimalCrossDistances n := by exact_mod_cast minimumPositive hn'
  have hs : score n ≤ M := (hC n hn').trans (le_max_left _ _)
  unfold score at hs
  rw [div_le_iff₀ (mul_pos hk (weightPositive hn'))] at hs
  have hroot : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  rw [div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
  calc
    _ ≤ M * (minimalCrossDistances n * (2 * Real.sqrt (Real.log n))) :=
      hs.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (weightUpper hn) hk.le) hp.le)
    _ = _ := by ring

theorem notLittleOOfLowerBound
    (lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n / Real.sqrt (Real.log n)) ≤ (minimalCrossDistances n : ℝ)) :
    ¬ ((fun n => (minimalCrossDistances n : ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ) / (n:ℝ).log.sqrt)) := by
  rintro hlittle
  obtain ⟨c,hc,hlo⟩ := lower
  obtain ⟨n,hn,hsmall⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (hlittle.bound (half_pos hc))).exists
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hratio : 0 < (n:ℝ) / Real.sqrt (Real.log n) :=
    div_pos (by linarith) (Real.sqrt_pos.mpr (Real.log_pos hn'))
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (minimalCrossDistances n : ℝ) by positivity),
    abs_of_pos hratio] at hsmall
  exact (not_lt_of_ge ((hlo n hn).trans hsmall))
    (mul_lt_mul_of_pos_right (half_lt_self hc) hratio)

#print axioms minimumAttained
#print axioms RecordBoard.comparison
#print axioms recordsFromUnbounded
#print axioms lowerBoundOfNoLargeRecords
#print axioms notLittleOOfLowerBound
end ClosingSequence

namespace ClosingSequence

/-- For level r the threshold is L/(r+1) and the allowed mass is 1/(r+1).
The entries are scaled masses, so a successful test means ≤ 1.
No monotonicity in r is needed. -/
theorem movingThreshold (scaled : ℕ → ℕ → ℝ)
    (fixed : ∀ r : ℕ, ∀ᶠ n in atTop, scaled n r ≤ 1) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ᶠ n in atTop, scaled n (r n) ≤ 1 := by
  classical
  let good (n : ℕ) := (range (n+1)).filter fun r => scaled n r ≤ 1
  let level (n : ℕ) := if h : (good n).Nonempty then (good n).max' h else 0
  refine ⟨level,tendsto_atTop.2 ?_,?_⟩
  · intro r
    filter_upwards [eventually_ge_atTop r,fixed r] with n hn hgood
    have hr : r ∈ good n := mem_filter.mpr ⟨mem_range.mpr (by omega),hgood⟩
    have ne : (good n).Nonempty := ⟨r,hr⟩
    unfold level
    rw [dite_eq_left ne]
    exact le_max' _ _ hr
  · filter_upwards [fixed 0] with n hgood
    have ne : (good n).Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hgood⟩⟩
    unfold level
    rw [dite_eq_left ne]
    exact (mem_filter.mp (max'_mem _ ne)).2

/-- Deterministic estimates for one path. The prefix error is bounded
uniformly over times and is charged only once. -/
structure Path where
  coarse : ℕ → ℝ
  joint : ℕ → ℝ
  conditionalLoss : ℕ → ℝ
  rarity : ℕ → ℝ
  cost : ℕ → ℝ

structure Accurate (p : Path) (m : ℕ) (L v : ℝ) : Prop where
  startCoarse : p.coarse 0 = 0
  startJoint : p.joint 0 = 0
  startConditional : p.conditionalLoss 0 = 0
  small : ∀ j < m, p.rarity j ≤ v/2
  nonnegative : ∀ j < m, 0 ≤ p.cost j
  total : ∑ j ∈ range m, p.cost j ≤ v/2
  coarseStep : ∀ j < m, p.coarse (j+1) - p.coarse j ≤ p.rarity j + p.cost j
  prefixLoss : ∀ j ≤ m, p.conditionalLoss j ≤ p.joint j + v/2
  determinant : ∀ j < m, p.joint j ≤ 12*v →
    min (p.rarity j + min (p.rarity j/2) (3*v)) (L-p.joint j-2*v) ≤
      p.conditionalLoss (j+1) - p.conditionalLoss j + p.cost j

def gapAt (p : Path) (v : ℝ) (j : ℕ) : Prop :=
  p.coarse j ≤ 11*v ∧ p.coarse j + v ≤ p.joint j

theorem firstStoppingGap {p : Path} {m : ℕ} {L v : ℝ}
    (hv : 0 < v) (hL : 20*v ≤ L) (accurate : Accurate p m L v)
    (hit : 10*v ≤ p.coarse m) :
    ∃ i ≤ m, gapAt p v i ∧ ∀ j < i, p.coarse j < 10*v := by
  classical
  have trigger : ∃ i, 10*v ≤ p.coarse i ∨ p.coarse i + v ≤ p.joint i := ⟨m,.inl hit⟩
  let i := Nat.find trigger
  have him : i ≤ m := Nat.find_min' trigger (.inl hit)
  have stop : 10*v ≤ p.coarse i ∨ p.coarse i + v ≤ p.joint i := Nat.find_spec trigger
  have before : ∀ j < i, p.coarse j < 10*v ∧ p.joint j < p.coarse j + v := by
    intro j hj
    exact ⟨lt_of_not_ge fun h => Nat.find_min trigger hj (.inl h),
      lt_of_not_ge fun h => Nat.find_min trigger hj (.inr h)⟩
  have hpartial : ∑ j ∈ range i, p.cost j ≤ v/2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono him) ?_) accurate.total
    exact fun j hj _ => accurate.nonnegative j (mem_range.mp hj)
  have hupper : p.coarse i ≤ 11*v := by
    obtain _ | k := i
    · rw [accurate.startCoarse]; linarith
    · have hki : k < k+1 := by omega
      have hkm : k < m := by omega
      have he : p.cost k ≤ v/2 := by
        refine le_trans (single_le_sum ?_ (mem_range.mpr hki)) hpartial
        exact fun j hj => accurate.nonnegative j (lt_of_lt_of_le (mem_range.mp hj) him)
      linarith [(before k hki).1, accurate.coarseStep k hkm, accurate.small k hkm]
  refine ⟨i,him,⟨hupper,?_⟩,fun j hj => (before j hj).1⟩
  rcases stop with high | gap
  · have coarseSum := sum_le_sum (s:=range i) (fun j hj =>
      accurate.coarseStep j (lt_of_lt_of_le (mem_range.mp hj) him))
    rw [sum_range_sub, accurate.startCoarse, sum_add_distrib] at coarseSum
    have gain : ∀ j ∈ range i, 3/2 * p.rarity j ≤
        p.conditionalLoss (j+1) - p.conditionalLoss j + p.cost j := by
      intro j hj
      obtain ⟨hc,hjnt⟩ := before j (mem_range.mp hj)
      have hm := lt_of_lt_of_le (mem_range.mp hj) him
      have hsmall := accurate.small j hm
      refine le_trans (le_min (le_add_of_sub_left_le ?_) ?_)
        (accurate.determinant j hm (by linarith))
      · exact le_min (by linarith) (by linarith)
      · linarith
    have totalGain := sum_le_sum gain
    rw [← mul_sum, sum_add_distrib, sum_range_sub, accurate.startConditional] at totalGain
    linarith [accurate.prefixLoss i him]
  · exact gap

#print axioms movingThreshold
#print axioms firstStoppingGap
end ClosingSequence

namespace ClosingSequence
open scoped Classical

/-- A real two-color graph with an independent projection. Its
image group can change with the board and the selected cell. -/
structure ProjectedGraph where
  red : Finset Plane
  blue : Finset Plane
  separate : Disjoint red blue
  edges : Finset (Plane × Plane)
  subset : edges ⊆ red ×ˢ blue
  quotient : Type
  group : AddCommGroup quotient
  project : Plane → quotient

namespace ProjectedGraph

def size (G : ProjectedGraph) : ℕ := #G.red + #G.blue
def displacement (e : Plane × Plane) := e.2 - e.1
def lengthSquare (e : Plane × Plane) := (dist e.1 e.2)^2

def projection (G : ProjectedGraph) (e : Plane × Plane) :=
  letI := G.group
  G.project e.2 - G.project e.1

def multiplicity (G : ProjectedGraph) (z : Plane) : ℕ :=
  #(G.edges.filter (fun e => displacement e = z))

def popular (G : ProjectedGraph) (v : ℝ) : Finset Plane :=
  (G.edges.image displacement).filter (fun z =>
    (G.size:ℝ) * Real.exp (-v) ≤ G.multiplicity z)

def covered (G : ProjectedGraph) (D : Finset Plane) :=
  #(G.edges.filter (fun e => displacement e ∈ D))

def light (G : ProjectedGraph) (v : ℝ) :=
  #(G.edges.filter (fun e => (G.multiplicity (displacement e) : ℝ) <
    (G.size:ℝ) * Real.exp (-v)))

theorem popularCard (G : ProjectedGraph) (v : ℝ) (hm : 0 < G.size) :
    (#(G.popular v) : ℝ) ≤ G.size * Real.exp v := by
  have hsize : (0:ℝ) < G.size := by exact_mod_cast hm
  have ht : Set.MapsTo displacement (G.edges : Set (Plane × Plane))
      (G.edges.image displacement : Set Plane) := fun _ he => mem_image_of_mem _ he
  have hsum : (∑ z ∈ G.edges.image displacement, G.multiplicity z) = #G.edges :=
    (card_eq_sum_card_fiberwise ht).symm
  have hbound : #G.edges ≤ G.size * G.size := by
    have hb := card_le_card G.subset
    rw [card_product] at hb
    exact hb.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have hsub : (∑ z ∈ G.popular v, G.multiplicity z) ≤ G.size * G.size := by
    refine le_trans (sum_le_sum_of_subset (filter_subset _ _)) ?_
    rw [hsum]
    exact hbound
  have hlb : (∑ _z ∈ G.popular v, (G.size:ℝ) * Real.exp (-v)) ≤
      ∑ z ∈ G.popular v, (G.multiplicity z:ℝ) :=
    sum_le_sum (fun _ hz => (mem_filter.mp hz).2)
  rw [sum_const, nsmul_eq_mul] at hlb
  apply le_of_mul_le_mul_right _ (mul_pos hsize (Real.exp_pos (-v)))
  calc
    _ ≤ _ := hlb
    _ ≤ (G.size:ℝ) * G.size := by exact_mod_cast hsub
    _ = _ := by rw [Real.exp_neg]; field_simp

theorem popularCovers (G : ProjectedGraph) (v : ℝ)
    (h : 2 * G.light v < #G.edges) : #G.edges < 2 * G.covered (G.popular v) := by
  have hpart := card_filter_add_card_filter_not (s:=G.edges) (fun e =>
    (G.multiplicity (displacement e):ℝ) < (G.size:ℝ) * Real.exp (-v))
  have hsub : #(G.edges.filter (fun e =>
      ¬ ((G.multiplicity (displacement e):ℝ) < (G.size:ℝ) * Real.exp (-v)))) ≤
      G.covered (G.popular v) := by
    apply card_le_card
    intro e he
    obtain ⟨he,hge⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,mem_filter.mpr ⟨mem_image_of_mem _ he,le_of_not_gt hge⟩⟩
  unfold light at h
  omega

/-- The finite hypotheses of the projected pair estimate, with b an upper bound on each log loss. -/
structure Test (G : ProjectedGraph) (v b : ℝ) : Prop where
  sizePos : 0 < G.size
  dense : (G.size:ℝ)^2 * Real.exp (-b) ≤ #G.edges
  pairs : (#(G.edges.image (fun e => (lengthSquare e,G.projection e))) : ℝ) ≤
    G.size * Real.exp b
  pins : ∀ x ∈ G.red, ∀ h : ℝ,
    (#(G.edges.filter (fun e => e.1 = x ∧ lengthSquare e = h)) : ℝ) ≤ Real.exp b
  fibers : ∀ z, (#(G.red.filter (fun x => G.project x = z)) : ℝ) ≤
    G.size * Real.exp (-v)
  curves : ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 → p.totalDegree ≤ 12 →
    (#((G.red ∪ G.blue).filter (fun x => MvPolynomial.eval (fun i => x i) p = 0)) : ℝ) ≤
    G.size * Real.exp (-v)
end ProjectedGraph

structure TestSequence where
  graph : ℕ → ProjectedGraph
  scale : ℕ → ℝ
  logLoss : ℕ → ℝ
  large : Tendsto (fun n => (graph n).size) atTop atTop
  diverges : Tendsto scale atTop atTop
  sublinear : scale =o[atTop] (fun n => Real.log (graph n).size)
  dominates : (fun n => Real.log (Real.log (graph n).size)) =o[atTop] scale
  losses : logLoss =o[atTop] scale
  tests : ∀ᶠ n in atTop, (graph n).Test (scale n) (logLoss n)

/-- Consequence of GeometryInput proved in ProjectedBridge. -/
def ProjectedPairsEstimate : Prop :=
  ∀ S : TestSequence, ∀ᶠ n in atTop,
    2 * (S.graph n).light (S.scale n) < #(S.graph n).edges

#print axioms ProjectedGraph.popularCard
#print axioms ProjectedGraph.popularCovers
end ClosingSequence

namespace ClosingSequence
open scoped Classical

/-- The intended potential is d(C) H(C).
It remains a parameter because the number-field and height arguments
are external. A fixed constant loss τ is permitted. -/
abbrev Potential := Finset Plane → Finset Plane → ℝ

def algebraic (A B : Finset Plane) : Prop :=
  ∀ x ∈ A ∪ B, ∀ i : Fin 2, IsAlgebraic ℚ (x i)

structure Rectangle where
  red : Finset Plane
  blue : Finset Plane
  n : ℕ
  positive : 0 < n
  equalRed : #red = n
  equalBlue : #blue = n
  separate : Disjoint red blue
  overAlgebraics : algebraic red blue

def Rectangle.k (C : Rectangle) := #(crossDistanceSet C.red C.blue)

def Rectangle.covered (C : Rectangle) (D : Finset Plane) :=
  #((C.red ×ˢ C.blue).filter fun e => ProjectedGraph.displacement e ∈ D)

def Rectangle.comparison (C : Rectangle) (τ : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ A B : Finset Plane, A ⊆ C.red → B ⊆ C.blue →
    #A = m → #B = m →
    τ * C.k * m * Real.sqrt (boardLog C.n) ≤
      (#(crossDistanceSet A B):ℝ) * C.n * Real.sqrt (boardLog m)

theorem correctionMono {s n : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    correction s ≤ correction n := by
  have hsm : (s:ℝ) ≤ n := by exact_mod_cast hsn
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hl : boardLog s ≤ boardLog n :=
    Real.log_le_log (by positivity) (by linarith)
  have hbase : 1 < 3 * boardLog s := by linarith [boardLogHalf hs]
  have hlog := Real.log_le_log (by linarith : 0 < 3 * boardLog s)
    (by linarith : 3 * boardLog s ≤ 3 * boardLog n)
  exact Real.exp_le_exp.mpr (neg_le_neg (by
    simpa only [one_div] using one_div_le_one_div_of_le (Real.log_pos hbase) hlog))

/-- The loss τ from restricting the palette occurs only once. -/
theorem inheritedComparison (P : RecordBoard) (C : Rectangle) {τ : ℝ}
    (hr : C.red ⊆ P.red) (hb : C.blue ⊆ P.blue)
    (quality : τ * C.k * P.n ≤ (P.k:ℝ) * C.n) :
    C.comparison τ := by
  intro m hm A B hA hB hAm hBm
  have hmn := card_le_card (hA.trans hr)
  rw [hAm,P.countRed] at hmn
  have hsn := card_le_card hr
  rw [C.equalRed,P.countRed] at hsn
  have hscale : Real.sqrt (boardLog C.n) ≤ Real.sqrt (boardLog P.n) :=
    Real.sqrt_le_sqrt (Real.log_le_log
      (by have := C.positive; positivity)
      (by gcongr))
  have hbase := P.comparison hm (hA.trans hr) (hB.trans hb) hAm hBm
  unfold weight at hbase
  have hfull : (P.k:ℝ) * m * Real.sqrt (boardLog C.n) ≤
      (#(crossDistanceSet A B):ℝ) * P.n * Real.sqrt (boardLog m) := by
    apply le_of_mul_le_mul_right _ (show 0 < correction m from Real.exp_pos _)
    calc
      _ ≤ (P.k:ℝ) * m * (Real.sqrt (boardLog P.n) * correction P.n) := by
        rw [mul_assoc ((P.k:ℝ)*m)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hscale (correctionMono hm hmn) (Real.exp_pos _).le
            (Real.sqrt_nonneg _)) (by positivity)
      _ ≤ _ := hbase
      _ = _ := by ring
  have hn : (0:ℝ) < P.n := by exact_mod_cast P.positive
  apply le_of_mul_le_mul_right _ hn
  calc
    _ = (τ*C.k*P.n) * ((m:ℝ)*Real.sqrt (boardLog C.n)) := by ring
    _ ≤ ((P.k:ℝ)*C.n) * ((m:ℝ)*Real.sqrt (boardLog C.n)) :=
      mul_le_mul_of_nonneg_right quality (by positivity)
    _ = (P.k:ℝ) * m * Real.sqrt (boardLog C.n) * C.n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfull (Nat.cast_nonneg C.n)
    _ = _ := by ring

def LocalHeightEstimate (dH : Potential) : Prop :=
  ∀ (C : ℕ → Rectangle) (v : ℕ → ℝ) (τ ρ : ℝ), 0 < τ → 0 < ρ →
    Tendsto (fun i => (C i).n) atTop atTop →
    Tendsto (fun i => (C i).n / (((C i).k:ℝ) * Real.sqrt (boardLog (C i).n))) atTop atTop →
    Tendsto (fun i => dH (C i).red (C i).blue / boardLog (C i).n) atTop atTop →
    v =o[atTop] (fun i => boardLog (C i).n) →
    (∀ᶠ i in atTop, (C i).comparison τ) →
    ∀ᶠ i in atTop, ∀ D : Finset Plane, (#D:ℝ) ≤ 2 * (C i).n * Real.exp (v i) →
      ((C i).covered D:ℝ) ≤ ρ * (C i).n^2

/-- Data extracted on the first large jump branch.
P is the algebraic realization of the selected record subsequence. -/
structure FirstBranch (dH : Potential) where
  S : TestSequence
  C : ℕ → Rectangle
  P : ℕ → RecordBoard
  τ : ℝ
  ρ : ℝ
  costPos : 0 < τ
  densityPos : 0 < ρ
  grows : Tendsto (fun i => (C i).n) atTop atTop
  normalized : Tendsto (fun i => (C i).n /
    (((C i).k:ℝ) * Real.sqrt (boardLog (C i).n))) atTop atTop
  height : Tendsto (fun i => dH (C i).red (C i).blue / boardLog (C i).n) atTop atTop
  scale : S.scale =o[atTop] (fun i => boardLog (C i).n)
  populations : ∀ᶠ i in atTop,
    (C i).red ⊆ (P i).red ∧ (C i).blue ⊆ (P i).blue ∧
    τ * (C i).k * (P i).n ≤ ((P i).k:ℝ) * (C i).n ∧
    (S.graph i).red ⊆ (C i).red ∧ (S.graph i).blue ⊆ (C i).blue ∧
    ρ * (C i).n^2 ≤ (#(S.graph i).edges : ℝ)

theorem excludeFirst {dH : Potential} (localBound : LocalHeightEstimate dH)
    (pairs : ProjectedPairsEstimate) (F : FirstBranch dH) : False := by
  have comp : ∀ᶠ i in atTop, (F.C i).comparison F.τ := by
    filter_upwards [F.populations] with i hi
    exact inheritedComparison (F.P i) (F.C i) hi.1 hi.2.1 hi.2.2.1
  have hlocal := localBound F.C F.S.scale F.τ (F.ρ/2) F.costPos (half_pos F.densityPos)
    F.grows F.normalized F.height F.scale comp
  obtain ⟨i,hl,ht,hpairs,hpop⟩ := (hlocal.and (F.S.tests.and
    ((pairs F.S).and F.populations))).exists
  obtain ⟨_,_,_,hr,hb,hd⟩ := hpop
  let G := F.S.graph i
  let D := G.popular (F.S.scale i)
  have hs : G.size ≤ 2 * (F.C i).n := by
    have ha := card_le_card hr
    have hc := card_le_card hb
    rw [(F.C i).equalRed] at ha
    rw [(F.C i).equalBlue] at hc
    unfold ProjectedGraph.size G
    omega
  have hlist : (#D:ℝ) ≤ 2 * (F.C i).n * Real.exp (F.S.scale i) :=
    (G.popularCard _ ht.sizePos).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Real.exp_pos _).le)
  have hc : G.covered D ≤ (F.C i).covered D :=
    card_le_card (filter_subset_filter _ (G.subset.trans (product_subset_product hr hb)))
  have hp : #G.edges < 2 * G.covered D := G.popularCovers _ hpairs
  have hpr : (#G.edges:ℝ) < 2 * (G.covered D:ℝ) := by exact_mod_cast hp
  have hcr : (G.covered D:ℝ) ≤ ((F.C i).covered D:ℝ) := by exact_mod_cast hc
  change F.ρ * ((F.C i).n:ℝ)^2 ≤ (#G.edges:ℝ) at hd
  linarith [hl D hlist]

#print axioms inheritedComparison
#print axioms excludeFirst
end ClosingSequence

namespace ClosingSequence
open scoped Classical

/-- Finite outcome space at one board size. No independence is
required among the events in this reduction. -/
structure Trial where
  sample : Finset ℕ
  weight : ℕ → ℝ
  nonneg : ∀ z ∈ sample, 0 ≤ weight z
  path : ℕ → Path
  steps : ℕ
  logSize : ℝ
  v : ℝ
  pos : 0 < v
  separates : 20*v ≤ logSize

def Trial.mass (T : Trial) (event : ℕ → Prop) :=
  ∑ z ∈ T.sample, if event z then T.weight z else 0

def Trial.reaches (T : Trial) (z : ℕ) :=
  10*T.v ≤ (T.path z).coarse T.steps

def Trial.inaccurate (T : Trial) (z : ℕ) :=
  ¬ Accurate (T.path z) T.steps T.logSize T.v

def Trial.selected (T : Trial) (chooseTime : ℕ → ℕ) (z : ℕ) :=
  chooseTime z ≤ T.steps ∧ gapAt (T.path z) T.v (chooseTime z) ∧
    ∀ j < chooseTime z, (T.path z).coarse j < 10*T.v

theorem selectPositiveMass (T : Trial) (ρ : ℝ)
    (hit : 2*ρ ≤ T.mass T.reaches) (miss : T.mass T.inaccurate ≤ ρ) :
    ∃ chooseTime : ℕ → ℕ, ρ ≤ T.mass (T.selected chooseTime) := by
  have existsTime (z : ℕ) : ∃ i : ℕ, T.reaches z → ¬ T.inaccurate z →
      i ≤ T.steps ∧ gapAt (T.path z) T.v i ∧ ∀ j < i, (T.path z).coarse j < 10*T.v := by
    by_cases h : T.reaches z ∧ ¬ T.inaccurate z
    · obtain ⟨i,hi⟩ := firstStoppingGap T.pos T.separates
        (not_not.mp (show ¬ ¬ Accurate (T.path z) T.steps T.logSize T.v from h.2)) h.1
      exact ⟨i,fun _ _ => hi⟩
    exact ⟨0,fun a b => (h ⟨a,b⟩).elim⟩
  choose chooseTime htime using existsTime
  refine ⟨chooseTime,?_⟩
  have cover : T.mass T.reaches ≤ T.mass T.inaccurate + T.mass (T.selected chooseTime) := by
    unfold Trial.mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have hw := T.nonneg z hz
    have himp : T.reaches z → ¬ T.inaccurate z → T.selected chooseTime z := htime z
    split_ifs <;> first | linarith | tauto
  linarith

/-- The external selected-law extraction must work for any choice,
including one inspecting the full path. The output graph uses only
edges surviving the global displacement cut. -/
def SelectedGraphs (T : ℕ → Trial) (ρ : ℝ) : Prop :=
  ∀ chooseTime : ℕ → ℕ → ℕ,
    (∀ᶠ n in atTop, ρ ≤ (T n).mass ((T n).selected (chooseTime n))) →
    ∃ S : TestSequence, ∀ᶠ n in atTop,
      S.scale n = (T n).v / 2 ∧
      (T n).logSize - 12*(T n).v ≤ Real.log (S.graph n).size ∧
      ∀ e ∈ (S.graph n).edges,
        ((S.graph n).multiplicity (ProjectedGraph.displacement e) : ℝ) <
          Real.exp ((T n).logSize - 13*(T n).v)

structure SlowBranch where
  trial : ℕ → Trial
  ρ : ℝ
  pos : 0 < ρ
  highLoss : ∀ᶠ n in atTop, 2*ρ ≤ (trial n).mass (trial n).reaches
  lowError : ∀ᶠ n in atTop, (trial n).mass (trial n).inaccurate ≤ ρ
  extract : SelectedGraphs trial ρ

theorem excludeSlow (pairs : ProjectedPairsEstimate) (B : SlowBranch) : False := by
  have choose (n : ℕ) : ∃ f : ℕ → ℕ,
      2*B.ρ ≤ (B.trial n).mass (B.trial n).reaches →
      (B.trial n).mass (B.trial n).inaccurate ≤ B.ρ →
      B.ρ ≤ (B.trial n).mass ((B.trial n).selected f) := by
    by_cases h : 2*B.ρ ≤ (B.trial n).mass (B.trial n).reaches ∧
        (B.trial n).mass (B.trial n).inaccurate ≤ B.ρ
    · obtain ⟨f,hf⟩ := selectPositiveMass (B.trial n) B.ρ h.1 h.2
      exact ⟨f,fun _ _ => hf⟩
    exact ⟨fun _ => 0,fun a b => (h ⟨a,b⟩).elim⟩
  choose f hf using choose
  obtain ⟨S,hS⟩ := B.extract f (by
    filter_upwards [B.highLoss,B.lowError] with n hhi hlo
    exact hf n hhi hlo)
  obtain ⟨n,⟨hscale,hsize,hcut⟩,ht,hpairs⟩ :=
    (hS.and (S.tests.and (pairs S))).exists
  have hstrict : Real.exp ((B.trial n).logSize - 13*(B.trial n).v) <
      ((S.graph n).size:ℝ) * Real.exp (-(S.scale n)) := by
    have hp : (0:ℝ) < (S.graph n).size := by exact_mod_cast ht.sizePos
    conv_rhs => lhs; rw [← Real.exp_log hp]
    rw [← Real.exp_add, Real.exp_lt_exp]
    linarith [(B.trial n).pos]
  have hall : #(S.graph n).edges ≤ (S.graph n).light (S.scale n) := by
    apply card_le_card
    exact fun e he => mem_filter.mpr ⟨he,(hcut e he).trans hstrict⟩
  omega

/-- The ordinary nonblank atoms in the first-step law. -/
structure OrdinaryLaw where
  atoms : Finset ℕ
  probability : ℕ → ℝ
  envelope : ℕ → ℝ
  positive : ∀ i ∈ atoms, 0 < probability i ∧ 0 < envelope i
  total : ∑ i ∈ atoms, probability i ≤ 1

def OrdinaryLaw.tail (O : OrdinaryLaw) (a : ℝ) :=
  ∑ i ∈ O.atoms, if a ≤ max 0 (Real.log (O.envelope i / O.probability i))
    then O.probability i else 0

def scaledTail (P : ℕ → RecordBoard) (O : ℕ → OrdinaryLaw) (n r : ℕ) :=
  ((r:ℝ)+1) * (O n).tail (boardLog (P n).n / ((r:ℝ)+1))

/-- The mass deleted using the moving threshold tends to zero. -/
theorem deletedMassSmall (P : ℕ → RecordBoard) (O : ℕ → OrdinaryLaw)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (h : ∀ᶠ n in atTop, scaledTail P O n (r n) ≤ 1) :
    Tendsto (fun n => (O n).tail (boardLog (P n).n / ((r n:ℝ)+1))) atTop (nhds 0) := by
  have hd : Tendsto (fun n => (r n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n => (r n:ℝ)) (fun _ => by linarith)
      (tendsto_natCast_atTop_atTop.comp hr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hd)
  · filter_upwards with n
    unfold OrdinaryLaw.tail
    exact sum_nonneg (fun i hi => by split_ifs; exact ((O n).positive i hi).1.le; exact le_rfl)
  · filter_upwards [h] with n hn
    change _ ≤ ((r n:ℝ)+1)⁻¹
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hn

/-- Paper estimates used at the boundary of the reduction.
The first alternative passes to a subsequence of first-step large jumps.
The second recomputes the law after the fixed deletion. -/
structure HistoryEstimates (dH : Potential) (P : ℕ → RecordBoard) where
  law : ℕ → OrdinaryLaw
  first : ∀ r : ℕ, (∃ᶠ n in atTop, 1 < scaledTail P law n r) →
    ∃ (F : FirstBranch dH) (u : ℕ → ℕ), StrictMono u ∧
      ∀ i, (F.P i).n = (P (u i)).n ∧ 1 < scaledTail P law (u i) r
  slow : ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    Tendsto (fun n => (law n).tail (boardLog (P n).n / ((r n:ℝ)+1))) atTop (nhds 0) →
    ∃ B : SlowBranch, ∀ᶠ n in atTop, (B.trial n).logSize = boardLog (P n).n

def HistoryInput (dH : Potential) : Prop :=
  ∀ P : ℕ → RecordBoard, LargeRecords P → Nonempty (HistoryEstimates dH P)

/-- Conditional lower bound on the minimum in the real plane.
The three paper inputs are deliberately separate. -/
theorem conditionalLowerBound (dH : Potential) (histories : HistoryInput dH)
    (localBound : LocalHeightEstimate dH) (pairs : ProjectedPairsEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n / Real.sqrt (Real.log n)) ≤ (minimalCrossDistances n : ℝ) := by
  apply lowerBoundOfNoLargeRecords
  intro P hP
  obtain ⟨E⟩ := histories P hP
  have fixed : ∀ r : ℕ, ∀ᶠ n in atTop, scaledTail P E.law n r ≤ 1 := by
    intro r
    by_contra hfail
    have hh := not_eventually.mp hfail
    simp only [not_le] at hh
    obtain ⟨F,_⟩ := E.first r hh
    exact excludeFirst localBound pairs F
  obtain ⟨r,hr,hte⟩ := movingThreshold (scaledTail P E.law) fixed
  obtain ⟨B,_⟩ := E.slow r hr (deletedMassSmall P E.law hr hte)
  exact excludeSlow pairs B

theorem conditionalNegativeAnswer (dH : Potential) (histories : HistoryInput dH)
    (localBound : LocalHeightEstimate dH) (pairs : ProjectedPairsEstimate) :
    ¬ ((fun n => (minimalCrossDistances n : ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ) / (n:ℝ).log.sqrt)) :=
  notLittleOOfLowerBound (conditionalLowerBound dH histories localBound pairs)

#print axioms selectPositiveMass
#print axioms excludeSlow
#print axioms deletedMassSmall
#print axioms conditionalLowerBound
#print axioms conditionalNegativeAnswer
end ClosingSequence
