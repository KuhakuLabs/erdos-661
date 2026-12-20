import ClosingSequence
import ProjectedCount

/-!
From a decomposition of all equal-key pairs to the conditional
negative answer. The geometric construction of the decomposition,
HistoryInput and LocalHeightEstimate remain paper inputs.
-/
open Filter Finset ClosingSequence ClosingSequence.ProjectedGraph
open scoped Classical
noncomputable section
namespace ProjectedBridge

abbrev Edge := Plane × Plane
def key (G : ProjectedGraph) (e : Edge) := (lengthSquare e, G.projection e)
def classes (G : ProjectedGraph) := G.edges.image (key G)
def rare (G : ProjectedGraph) (v : ℝ) :=
  G.edges.filter fun e => (G.multiplicity (displacement e) : ℝ) < G.size * Real.exp (-v)
def fiber (G : ProjectedGraph) (v : ℝ) (k : ℝ × G.quotient) :=
  (rare G v).filter fun e => key G e = k
def freq (G : ProjectedGraph) (v : ℝ) (k : ℝ × G.quotient) : ℝ := #(fiber G v k)

theorem sumFreq (G : ProjectedGraph) (v : ℝ) :
    ∑ k ∈ classes G, freq G v k = (G.light v : ℝ) := by
  have h : Set.MapsTo (key G) (rare G v : Set Edge) (classes G) :=
    fun _ he => mem_image_of_mem _ (mem_filter.mp he).1
  unfold freq
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise h).symm

theorem squares (G : ProjectedGraph) (v : ℝ) (P : Finset (Edge × Edge))
    (h : ∀ e ∈ rare G v, ∀ f ∈ rare G v, key G e = key G f → (e,f) ∈ P) :
    ∑ k ∈ classes G, freq G v k ^ 2 ≤ (#P : ℝ) := by
  let F := fun k => fiber G v k ×ˢ fiber G v k
  have dis : Set.PairwiseDisjoint (classes G : Set _) F := by
    intro i _ j _ hne
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact hne ((mem_filter.mp (mem_product.mp hp).1).2.symm.trans
      (mem_filter.mp (mem_product.mp hq).1).2)
  have sub : (classes G).biUnion F ⊆ P := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    exact h _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hc := card_le_card sub
  rw [card_biUnion dis] at hc
  simp only [F,card_product] at hc
  simp only [freq,pow_two]
  exact_mod_cast hc

theorem unionBound {ι α : Type*} [DecidableEq α] (I : Finset ι) (F : ι → Finset α)
    (b : ℝ) (h : ∀ i ∈ I, (#(F i) : ℝ) ≤ b) :
    (#(I.biUnion F) : ℝ) ≤ I.card * b := by
  have hl : (#(I.biUnion F) : ℝ) ≤ ∑ i ∈ I, (#(F i) : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := I) (t := F))
  have hu := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hu
  exact hl.trans hu

def withDisplacement (G : ProjectedGraph) (v : ℝ) (z : Plane) :=
  (rare G v).filter fun f => displacement f = z
theorem fromSingleEdge (G : ProjectedGraph) (v : ℝ) (z : Plane) :
    (#(withDisplacement G v z) : ℝ) ≤ G.size * Real.exp (-v) := by
  by_cases hx : (withDisplacement G v z).Nonempty
  · obtain ⟨e,he⟩ := hx
    obtain ⟨hr,rfl⟩ := mem_filter.mp he
    have hsub : #(withDisplacement G v (displacement e)) ≤ G.multiplicity (displacement e) :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    exact (Nat.cast_le.mpr hsub).trans (mem_filter.mp hr).2.le
  · rw [not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero]
    positivity


def angular (G : ProjectedGraph) (v : ℝ) (A : Finset (Plane → Plane)) :=
  G.edges.biUnion fun e => A.biUnion fun a =>
    {e} ×ˢ withDisplacement G v (a (displacement e))

def pinPairs (G : ProjectedGraph) (R : Finset Edge) :=
  R.biUnion fun r => G.blue.biUnion fun y =>
    {(r.1,y)} ×ˢ G.edges.filter fun f => f.1 = r.2 ∧ lengthSquare f = lengthSquare (r.1,y)

theorem angleCount (G : ProjectedGraph) (v : ℝ) (A : Finset (Plane → Plane)) :
    (#(angular G v A) : ℝ) ≤
      (G.size:ℝ)^2 * A.card * (G.size * Real.exp (-v)) := by
  have hed : (#G.edges : ℝ) ≤ (G.size : ℝ)^2 := by
    have h := card_le_card G.subset
    rw [card_product] at h
    rw [pow_two]
    exact_mod_cast h.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  unfold angular
  rw [mul_assoc]
  refine le_trans (unionBound _ _ _ ?_) (mul_le_mul_of_nonneg_right hed (by positivity))
  intro e _
  refine unionBound _ _ _ ?_
  intro a _
  rw [card_product,card_singleton,one_mul]
  apply fromSingleEdge

theorem pinCount {G : ProjectedGraph} {v b : ℝ} (test : G.Test v b)
    (R : Finset Edge) (rs : R ⊆ G.red ×ˢ G.red) :
    (#(pinPairs G R) : ℝ) ≤ (R.card:ℝ) * G.size * Real.exp b := by
  unfold pinPairs
  rw [mul_assoc]
  refine unionBound _ _ _ ?_
  intro r hr
  have hb : (#G.blue : ℝ) ≤ G.size := by exact_mod_cast Nat.le_add_left _ _
  refine le_trans (unionBound _ _ _ ?_) (mul_le_mul_of_nonneg_right hb (by positivity))
  intro y _
  rw [card_product,card_singleton,one_mul]
  exact test.pins _ (mem_product.mp (rs hr)).2 _

def zoom (v : ℝ) := Real.exp (v / 48000)

/-- Outputs of the geometry in Section 12.1, for *all* edges.
No inequality here uses rare edge counts, rare frequencies or a
discarded mass fraction. The linear maps for
the two parities act by multiplication or by conjugate multiplication. -/
structure Split (G : ProjectedGraph) (v : ℝ) where
  angles : Finset (Plane → Plane)
  rich : Finset (Edge × Edge)
  heavy : Finset Edge
  red : heavy ⊆ G.red ×ˢ G.red
  groups : Finset ℕ
  blocks : ℕ → Finset (Edge × Edge)
  load : ℕ → ℝ
  cover : ∀ e ∈ G.edges, ∀ f ∈ G.edges, lengthSquare e = lengthSquare f →
    G.projection e = G.projection f →
    (∃ a ∈ angles, displacement f = a (displacement e)) ∨ (e,f) ∈ rich ∨
      (e.1,f.1) ∈ heavy ∨ ∃ i ∈ groups, (e,f) ∈ blocks i
  angleBound : (#angles : ℝ) ≤ Real.exp (v/2)
  richBound : (#rich : ℝ) ≤ (G.size : ℝ)^3 * Real.exp (-v/1000)
  heavyBound : (#heavy : ℝ) ≤ (G.size : ℝ)^2 * Real.exp (-v/2)
  H : ℝ
  A : ℝ
  hH : 0 ≤ H
  hA : 0 ≤ A
  smallH : H ≤ G.size / zoom v ^ 20
  smallA : A ≤ zoom v
  mass : ∑ i ∈ groups, load i ≤ 2 * (G.size:ℝ)^2
  number : (groups.card : ℝ) * H^2 ≤ 5 * (G.size:ℝ)^2
  perGroup : ∀ i ∈ groups, (#(blocks i):ℝ) ≤
    A * (H * Real.log G.size + G.size / zoom v ^ 6 + H + H * zoom v ^ 6) * load i +
    A * H^3 * (zoom v ^ 6)^2

theorem pairCover {G : ProjectedGraph} {v b : ℝ} (test : G.Test v b) (P : Split G v) :
    ∑ k ∈ classes G, freq G v k ^ 2 ≤
      (G.size:ℝ)^2 * P.angles.card * (G.size * Real.exp (-v)) + P.rich.card +
      P.heavy.card * G.size * Real.exp b + ∑ i ∈ P.groups, (#(P.blocks i):ℝ) := by
  let U := angular G v P.angles
  let V := pinPairs G P.heavy
  let W := P.groups.biUnion P.blocks
  have hu := squares G v (U ∪ P.rich ∪ V ∪ W) (by
    intro e he f hf hef
    have he' := (mem_filter.mp he).1
    have hf' := (mem_filter.mp hf).1
    obtain ⟨h,k⟩ := Prod.mk.inj hef
    simp only [mem_union]
    rcases P.cover e he' f hf' h k with ⟨a,ha,hd⟩|hr|ht|hs
    · exact .inl (.inl (.inl (mem_biUnion.mpr ⟨e,he',mem_biUnion.mpr
        ⟨a,ha,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hf,hd⟩⟩⟩⟩)))
    · exact .inl (.inl (.inr hr))
    · exact .inl (.inr (mem_biUnion.mpr ⟨(e.1,f.1),ht,mem_biUnion.mpr
        ⟨e.2,(mem_product.mp (G.subset he')).2,mem_product.mpr
        ⟨mem_singleton_self _,mem_filter.mpr ⟨hf',rfl,h.symm⟩⟩⟩⟩))
    · exact .inr (mem_biUnion.mpr hs))
  have hun : #(U ∪ P.rich ∪ V ∪ W) ≤ #U + #P.rich + #V + ∑ i ∈ P.groups, #(P.blocks i) :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      card_biUnion_le)
  have ht : (#(U ∪ P.rich ∪ V ∪ W):ℝ) ≤ (#U:ℝ) + #P.rich + #V +
      ∑ i ∈ P.groups, (#(P.blocks i):ℝ) := by exact_mod_cast hun
  exact hu.trans (ht.trans (add_le_add
    (add_le_add (add_le_add (angleCount G v P.angles) le_rfl) (pinCount test _ P.red)) le_rfl))

theorem expBound (v t m : ℝ) (hm : 0 ≤ m) (ht : t ≤ -5 * (v/48000)) :
    m * Real.exp t ≤ m / zoom v ^ 5 := by
  rw [zoom, ← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hm
  norm_num
  linarith

theorem testPass {G : ProjectedGraph} {v b : ℝ} (test : G.Test v b) (P : Split G v)
    (hv : 0 ≤ v) (hz : 8 < zoom v) (hl : Real.log G.size ≤ zoom v)
    (hb : b ≤ v/48000) : 2 * G.light v < #G.edges := by
  have hm : (0:ℝ) < G.size := by exact_mod_cast test.sizePos
  have hL : 0 ≤ Real.log G.size := Real.log_nonneg (by exact_mod_cast test.sizePos)
  have ctl : (#(classes G):ℝ) ≤ G.size * zoom v :=
    test.pairs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hm.le)
  have he : G.size / zoom v * G.size ≤ (#G.edges:ℝ) := by
    refine le_trans ?_ test.dense
    rw [zoom,div_eq_mul_inv,← Real.exp_neg]
    calc
      _ = (G.size:ℝ)^2 * Real.exp (-(v/48000)) := by ring
      _ ≤ _ := by gcongr
  have ha : (#P.angles:ℝ) * (G.size * Real.exp (-v)) ≤ G.size / zoom v ^ 5 := by
    refine (mul_le_mul_of_nonneg_right P.angleBound (by positivity)).trans ?_
    rw [mul_left_comm,← Real.exp_add]
    exact expBound _ _ _ hm.le (by linarith)
  have hr : (#P.rich:ℝ) ≤ (G.size:ℝ)^3 / zoom v ^ 5 :=
    P.richBound.trans (expBound _ _ _ (by positivity) (by linarith))
  have ht : (#P.heavy:ℝ) * Real.exp b ≤ (G.size:ℝ)^2 / zoom v ^ 5 := by
    refine (mul_le_mul_of_nonneg_right P.heavyBound (by positivity)).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact expBound _ _ _ (by positivity) (by linarith)
  have scale := ProjectedCount.checkScale _ _ _ _ _ _ _ _ _ _ _ _ hz hm P.hH hL
    (Nat.cast_nonneg _) P.smallH P.smallA hl ctl he ha hr ht
  have h := ProjectedCount.rareEdgeBound (classes G) (freq G v) P.groups P.load
    (fun i => (#(P.blocks i):ℝ)) G.size P.H (zoom v ^ 6) P.A (Real.log G.size)
    (#G.edges) P.angles.card (G.size * Real.exp (-v)) P.rich.card P.heavy.card
    (Real.exp b) hm.le P.hH (by unfold zoom; positivity) P.hA hL (Nat.cast_nonneg _)
    P.mass P.number P.perGroup (pairCover test P) scale
  rw [sumFreq] at h
  exact_mod_cast h

/-- Only the geometric decomposition of equal-key pairs is external.
The choice H = ceil(m exp(-v/1000)) works eventually in the paper.
The decomposition uses the curve and red fiber caps from Test. -/
def GeometryInput : Prop :=
  ∀ S : TestSequence, ∀ᶠ i in atTop, Nonempty (Split (S.graph i) (S.scale i))

theorem projectedEstimate (geom : GeometryInput) : ProjectedPairsEstimate := by
  intro S
  have hz : Tendsto (fun i => zoom (S.scale i)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (S.diverges.atTop_div_const (by norm_num : (0:ℝ) < 48000))
  filter_upwards [geom S,S.tests,S.diverges.eventually (eventually_ge_atTop 0),
    hz.eventually (eventually_gt_atTop 8),
    S.dominates.bound (by norm_num : (0:ℝ) < 1/48000),
    S.losses.bound (by norm_num : (0:ℝ) < 1/48000)] with i hP hT hv hz' hL hb
  obtain ⟨P⟩ := hP
  refine testPass hT P hv hz' ?_ ?_
  · rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hv] at hL
    have hu := (le_abs_self _).trans hL
    exact Real.le_exp_of_log_le (by linarith)
  · rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hv] at hb
    exact (le_abs_self _).trans (hb.trans (by linarith))

theorem lowerBound (dH : Potential) (histories : HistoryInput dH)
    (localBound : LocalHeightEstimate dH) (geom : GeometryInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n / Real.sqrt (Real.log n)) ≤ (minimalCrossDistances n : ℝ) :=
  conditionalLowerBound dH histories localBound (projectedEstimate geom)

theorem negativeAnswer (dH : Potential) (histories : HistoryInput dH)
    (localBound : LocalHeightEstimate dH) (geom : GeometryInput) :
    ¬ ((fun n => (minimalCrossDistances n : ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ) / (n:ℝ).log.sqrt)) :=
  conditionalNegativeAnswer dH histories localBound (projectedEstimate geom)

#print axioms sumFreq
#print axioms squares
#print axioms fromSingleEdge
#print axioms angleCount
#print axioms pinCount
#print axioms pairCover
#print axioms testPass
#print axioms projectedEstimate
#print axioms lowerBound
#print axioms negativeAnswer

end ProjectedBridge
