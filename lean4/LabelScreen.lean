import Mathlib

/-!
§9.8. The input law is the actual law after all initial cuts.
There is no lower bound on its marginal from a comparison from above.
-/
namespace LabelScreen
open Finset

variable {H I : Type*} [Fintype H] [Fintype I]

/-- A selector may depend on both the history and the label. The cost
is still in the original joint law, before conditioning on selection. -/
theorem discarded (q : I → H → ℝ) (s : I → H → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hq : ∀ i h, 0 ≤ q i h) (hs : ∀ i h, s i h ≤ 1)
    (cut : ∀ i h, δ ≤ ∑ j, q j h → s i h = 0) :
    ∑ i, ∑ h, q i h * s i h ≤ (Fintype.card H : ℝ) * δ := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : H, δ := by
      refine sum_le_sum fun h _ => ?_
      by_cases low : (∑ i, q i h) < δ
      · exact (sum_le_sum (fun i _ => mul_le_of_le_one_right (hq i h)
          (hs i h))).trans low.le
      simp [fun i => cut i h (le_of_not_gt low), hδ]
    _ = _ := by simp

/-- The realized conditional likelihood ratio is at least b>0 on
the retained labels of one history. The count is simultaneous for all
choices of retained subsets, without normalizing by their mass. -/
theorem labelCount (p r : H → ℝ) (δ b : ℝ) (hb : 0 ≤ b)
    (hp : ∀ h, 0 ≤ p h) (norm : ∑ h, p h ≤ 1)
    (S : Finset H) (above : ∀ h ∈ S, δ ≤ r h)
    (tilt : ∀ h ∈ S, b * r h ≤ p h) :
    (S.card : ℝ) * (b * δ) ≤ 1 := by
  calc
    _ = ∑ _ ∈ S, b * δ := by simp
    _ ≤ ∑ h ∈ S, p h := sum_le_sum fun h hh =>
      (mul_le_mul_of_nonneg_left (above h hh) hb).trans (tilt h hh)
    _ ≤ ∑ h, p h := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun h _ _ => hp h
    _ ≤ 1 := norm

/-- Discard labels whose surviving contribution is less than half.
This is done before the displacement cut. -/
theorem halfMass (a r : H → ℝ) (s : H → ℝ)
    (hs : ∀ h, s h ≤ r h)
    (ha : ∀ h, r h ≤ 2 * s h → a h = 0)
    (bound : ∀ h, a h ≤ r h) :
    ∑ h, a h ≤ 2 * ∑ h, (r h - s h) := by
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  by_cases c : r h ≤ 2 * s h
  · rw [ha h c]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hs h))
  linarith only [c, bound h]

#print axioms discarded
#print axioms labelCount
#print axioms halfMass

end LabelScreen
