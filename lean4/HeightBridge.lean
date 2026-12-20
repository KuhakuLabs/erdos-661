import ProjectedBridge

/-!
The two conditional conclusions below use the same potential for the
history and high multiplicity estimates. The third input is the geometric
decomposition of equal-key pairs. All three are supplied on paper.
-/
open Filter Finset ClosingSequence
noncomputable section
namespace HeightBridge
open scoped Classical
open ProjectedGraph

/-- Ordered pairs including the diagonal. -/
def pairs (C : Rectangle) :=
  (C.red ∪ C.blue) ×ˢ (C.red ∪ C.blue)

def frequency (C : Rectangle) (z : Plane) :=
  #((pairs C).filter fun e => displacement e = z)

def hits (C : Rectangle) (u : ℝ) :=
  (pairs C).filter fun e =>
    (2 * (C.n : ℝ)) * Real.exp (-u) ≤ frequency C (displacement e)

def alpha (C : Rectangle) (u : ℝ) :=
  (#(hits C u) : ℝ) / (#(pairs C) : ℝ)

theorem pairSize (C : Rectangle) : (#(pairs C) : ℝ) = 4 * (C.n : ℝ)^2 := by
  rw [pairs, card_product, card_union_of_disjoint C.separate, C.equalRed, C.equalBlue]
  push_cast
  ring

/-- Only the rare part of the list is summed, using full-board frequencies. -/
theorem countList (C : Rectangle) (D : Finset Plane) (u : ℝ) :
    (C.covered D : ℝ) ≤ #(hits C u) + (#D : ℝ) * (2*C.n*Real.exp (-u)) := by
  let b := 2 * (C.n : ℝ) * Real.exp (-u)
  let rare := D.filter fun z => (frequency C z : ℝ) < b
  let low := (pairs C).filter fun e => displacement e ∈ rare
  have hinc : ((C.red ×ˢ C.blue).filter fun e => displacement e ∈ D) ⊆
      hits C u ∪ low := by
    intro e he
    obtain ⟨hp,hz⟩ := mem_filter.mp he
    have he' : e ∈ pairs C :=
      product_subset_product subset_union_left subset_union_right hp
    rcases le_or_gt b (frequency C (displacement e) : ℝ) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨he',h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he',mem_filter.mpr ⟨hz,h⟩⟩)
  have hlow : (#low : ℝ) ≤ (#D : ℝ)*b := by
    have heq : #low = ∑ z ∈ rare, frequency C z :=
      (sum_card_fiberwise_eq_card_filter _ _ displacement).symm
    rw [heq, Nat.cast_sum]
    calc
      _ ≤ ∑ _z ∈ rare, b := sum_le_sum fun _ hz => (mem_filter.mp hz).2.le
      _ = (#rare : ℝ)*b := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast
        (card_le_card (filter_subset _ _) : #rare ≤ #D)) (by unfold b; positivity)
  exact le_trans (by exact_mod_cast (card_le_card hinc).trans (card_union_le _ _))
    (add_le_add (le_refl (#(hits C u) : ℝ)) hlow)

/-- A nonnegative shift controls lists even for negative v. -/
def shift (ρ v : ℝ) := |v| + |Real.log (8/ρ)|

theorem coveredBound (C : Rectangle) (D : Finset Plane) (v ρ : ℝ) (hp : 0 < ρ)
    (hs : (#D : ℝ) ≤ 2*C.n*Real.exp v)
    (ha : alpha C (shift ρ v) ≤ ρ/8) :
    (C.covered D : ℝ) ≤ ρ*(C.n : ℝ)^2 := by
  have hn := C.positive
  unfold alpha at ha
  rw [pairSize] at ha
  have hh := (div_le_iff₀ (by positivity : 0 < 4*(C.n : ℝ)^2)).mp ha
  have he : Real.exp (v + -shift ρ v) ≤ ρ/8 := by
    calc
      _ ≤ Real.exp (-Real.log (8/ρ)) := Real.exp_le_exp.mpr (by
        unfold shift
        linarith [le_abs_self v, le_abs_self (Real.log (8/ρ))])
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]
  apply (countList C D _).trans
  calc
    _ ≤ ρ/8*(4*(C.n : ℝ)^2) + 2*C.n*Real.exp v*(2*C.n*Real.exp (-shift ρ v)) :=
      add_le_add hh (mul_le_mul_of_nonneg_right hs (by positivity))
    _ = ρ/8*(4*(C.n : ℝ)^2) + 4*(C.n : ℝ)^2*Real.exp (v + -shift ρ v) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (C.n : ℝ))]

/-- High-branch paper input only. The bound may depend on the entire
sequence and the fixed comparison constant. Failure for every K along
a sequence would give a subsequence with unbounded sixth-power ratio. -/
def HighMultiplicity (dH : Potential) : Prop :=
  ∀ (C : ℕ → Rectangle) (u : ℕ → ℝ) (τ : ℝ), 0 < τ →
    Tendsto (fun i => (C i).n) atTop atTop →
    Tendsto (fun i => (C i).n / (((C i).k:ℝ) * Real.sqrt (boardLog (C i).n))) atTop atTop →
    Tendsto (fun i => dH (C i).red (C i).blue / boardLog (C i).n) atTop atTop →
    u =o[atTop] (fun i => boardLog (C i).n) →
    (∀ i, 0 ≤ u i) → (∀ᶠ i in atTop, (C i).comparison τ) →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      (alpha (C i) (u i))^6 * boardLog (C i).n ≤
        K * (u i + Real.log (boardLog (C i).n))

theorem localHeight {dH : Potential} (high : HighMultiplicity dH) :
    LocalHeightEstimate dH := by
  intro C v τ ρ ht hp hn hnormalized hh hv hc
  let L := fun i => boardLog (C i).n
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hconst : (fun _ : ℕ => |Real.log (8/ρ)|) =o[atTop] L := by
    apply Asymptotics.isLittleO_const_left.mpr
    exact Or.inr (tendsto_atTop_mono (fun i => by simpa using le_abs_self (L i)) hL)
  have hs : (fun i => shift ρ (v i)) =o[atTop] L := hv.abs_left.add hconst
  have hlog : (fun i => Real.log (L i)) =o[atTop] L :=
    Real.isLittleO_log_id_atTop.comp_tendsto hL
  obtain ⟨K,hk,hm⟩ := high C _ τ ht hn hnormalized hh hs
    (fun _ => by unfold shift; positivity) hc
  have hratio : 0 < (ρ/8)^6/K := by positivity
  filter_upwards [hm,hL.eventually (eventually_gt_atTop 1),
    (hs.add hlog).bound hratio] with i hi hl hsmall
  intro D hD
  apply coveredBound (C i) D _ _ hp hD
  have hpos : 0 < L i := by linarith
  change alpha (C i) (shift ρ (v i)) ^ 6 * L i ≤
    K * (shift ρ (v i) + Real.log (L i)) at hi
  change ‖shift ρ (v i) + Real.log (L i)‖ ≤ (ρ/8)^6/K * ‖L i‖ at hsmall
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hpos] at hsmall
  have hpower := hi.trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsmall) hk.le)
  rw [← mul_assoc,mul_div_cancel₀ _ hk.ne'] at hpower
  by_contra! h
  exact (not_lt_of_ge hpower) (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ h (by positivity) (by norm_num)) hpos)

theorem lowerBound (dH : Potential) (histories : HistoryInput dH)
    (high : HighMultiplicity dH) (geom : ProjectedBridge.GeometryInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n / Real.sqrt (Real.log n)) ≤ (minimalCrossDistances n : ℝ) :=
  ProjectedBridge.lowerBound dH histories (localHeight high) geom

theorem negativeAnswer (dH : Potential) (histories : HistoryInput dH)
    (high : HighMultiplicity dH) (geom : ProjectedBridge.GeometryInput) :
    ¬ ((fun n => (minimalCrossDistances n : ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ) / (n:ℝ).log.sqrt)) :=
  ProjectedBridge.negativeAnswer dH histories (localHeight high) geom

#print axioms pairSize
#print axioms countList
#print axioms coveredBound
#print axioms localHeight
#check lowerBound
#check negativeAnswer
#print axioms lowerBound
#print axioms negativeAnswer
end HeightBridge
