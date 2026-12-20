import Mathlib

namespace ProjectedCount

variable {ι : Type*}

def load (mass : ι → ℕ) (g : List ι) : ℕ := (g.map mass).sum

/-- Keep all correspondences of each label together.
The initial group is the only one allowed below half capacity. -/
theorem pack (mass : ι → ℕ) (capacity : ℕ)
    (labels : List ι) (small : ∀ i ∈ labels, 2 * mass i ≤ capacity) :
    ∃ (head : List ι) (tail : List (List ι)),
      head ++ tail.flatten = labels ∧ 2 * load mass head ≤ capacity ∧
      ∀ g ∈ tail, capacity ≤ 2 * load mass g ∧ load mass g ≤ capacity := by
  induction labels with
  | nil => exact ⟨[], [], by simp [load]⟩
  | cons i labels ih =>
    obtain ⟨head, tail, heq, hhead, htail⟩ := ih (fun j hj => small j (by simp [hj]))
    have hi := small i (by simp)
    have hs : load mass (i :: head) = mass i + load mass head := by simp [load]
    by_cases h : 2 * load mass (i :: head) ≤ capacity
    · exact ⟨i :: head, tail, by simp [heq], h, htail⟩
    · refine ⟨[], (i :: head) :: tail, by simp [heq], by simp [load], ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · omega
      · exact htail g hg

theorem packSize (mass : ι → ℕ) (capacity : ℕ) (head : List ι)
    (tail : List (List ι))
    (full : ∀ g ∈ tail, capacity ≤ 2 * load mass g) :
    (head :: tail).length * capacity ≤
      2 * load mass (head ++ tail.flatten) + capacity := by
  have tailSize : tail.length * capacity ≤ 2 * load mass tail.flatten := by
    induction tail with
    | nil => simp
    | cons g tail ih =>
      have t := ih (fun h hh => full h (by simp [hh]))
      have u := full g (by simp)
      simp only [List.length_cons, Nat.add_mul, one_mul,
        List.flatten_cons, load, List.map_append, List.sum_append] at *
      omega
  simp only [List.length_cons, Nat.add_mul, one_mul, load, List.map_append,
    List.sum_append] at *
  omega

/-- Sum the medium rich, plane crossing and residual costs.
The parameter A covers the constants in the two incidence estimates. -/
theorem bundleEstimate (s : Finset ι) (size cost : ι → ℝ)
    (m H r A L : ℝ) (hm : 0 ≤ m) (hH : 0 ≤ H) (hr : 0 < r)
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (mass : ∑ i ∈ s, size i ≤ 2 * m^2)
    (number : (s.card : ℝ) * H^2 ≤ 5 * m^2)
    (perGroup : ∀ i ∈ s, cost i ≤
       A * (H * L + m/r + H + H*r) * size i + A * H^3 * r^2) :
    ∑ i ∈ s, cost i ≤ m^2 *
      (2 * A * (H * L + m/r + H + H*r) + 5 * A * H * r^2) := by
  calc
    _ ≤ ∑ i ∈ s, (A * (H * L + m/r + H + H*r) * size i + A * H^3 * r^2) :=
      Finset.sum_le_sum perGroup
    _ = A * (H * L + m/r + H + H*r) * (∑ i ∈ s, size i) +
        (s.card * (H^2 : ℝ)) * (A * H * r^2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ A * (H * L + m/r + H + H*r) * (2 * m^2) +
        (5 * m^2) * (A * H * r^2) :=
      add_le_add (mul_le_mul_of_nonneg_left mass (by positivity))
        (mul_le_mul_of_nonneg_right number (by positivity))
    _ = _ := by ring

/-- Finite analytic step of the projected pair estimate. Each frequency counts rare edges
in a single (h,D) class. The external incidence bounds are inputs.
Angles include both parities and the translation angle. -/
theorem rareEdgeBound {γ : Type*} (classes : Finset γ) (freq : γ → ℝ)
    (groups : Finset ι) (size cost : ι → ℝ)
    (m H r A L edgeCount angleCount multiplicity richCost heavyRed pin : ℝ)
    (hm : 0 ≤ m) (hH : 0 ≤ H) (hr : 0 < r) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (he : 0 ≤ edgeCount)
    (mass : ∑ i ∈ groups, size i ≤ 2 * m^2)
    (number : (groups.card : ℝ) * H^2 ≤ 5 * m^2)
    (perGroup : ∀ i ∈ groups, cost i ≤
       A * (H * L + m/r + H + H*r) * size i + A * H^3 * r^2)
    (pairCover : ∑ c ∈ classes, freq c ^ 2 ≤
       m^2 * angleCount * multiplicity + richCost + heavyRed * m * pin +
       ∑ i ∈ groups, cost i)
    (scale : 4 * classes.card * (m^2 * angleCount * multiplicity +
       richCost + heavyRed * m * pin + m^2 *
       (2 * A * (H * L + m/r + H + H*r) + 5 * A * H * r^2)) < edgeCount^2) :
    2 * (∑ c ∈ classes, freq c) < edgeCount := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq classes (fun _ => (1:ℝ)) freq
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  have hu := pairCover.trans (add_le_add le_rfl
    (bundleEstimate groups size cost m H r A L hm hH hr hA hL mass number perGroup))
  have hs := hc.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  by_contra! hf
  have := pow_le_pow_left₀ he hf 2
  nlinarith only [hs, scale, this]

/-- For u=v/1000 take s=exp(u/48). H, the absolute constant A
and L=log m satisfy these one-sided bounds eventually. -/
theorem checkScale (s m H A L count edgeCount angleCount multiplicity richCost heavyRed pin : ℝ)
    (hs : 8 < s) (hm : 0 < m) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hcnt : 0 ≤ count)
    (hsH : H ≤ m/s^20) (hsA : A ≤ s) (hsL : L ≤ s)
    (hc : count ≤ m*s) (he : m/s * m ≤ edgeCount)
    (ha : angleCount * multiplicity ≤ m/s^5)
    (hr : richCost ≤ m^3/s^5)
    (ht : heavyRed * pin ≤ m^2/s^5) :
    4 * count * (m^2 * angleCount * multiplicity +
       richCost + heavyRed * m * pin + m^2 *
       (2 * A * (H * L + m/s^6 + H + H*s^6) + 5 * A * H * (s^6)^2)) < edgeCount^2 := by
  have sp : 0 < s := by linarith
  have lower : 1 ≤ s := by linarith
  have hpow (i j : ℕ) (lt : i ≤ j) : m/s^j ≤ m/s^i :=
    div_le_div_of_nonneg_left hm.le (by positivity) (pow_le_pow_right₀ lower lt)
  have a : H * L ≤ m/s^6 := calc
    _ ≤ (m/s^20) * s := by gcongr
    _ = m/s^19 := by field_simp
    _ ≤ _ := hpow 6 19 (by decide)
  have b : H * s^6 ≤ m/s^6 := calc
    _ ≤ (m/s^20) * s^6 := by gcongr
    _ = m/s^14 := by field_simp
    _ ≤ _ := hpow 6 14 (by decide)
  have c : H * (s^6)^2 ≤ m/s^6 := calc
    _ ≤ (m/s^20) * (s^6)^2 := by gcongr
    _ = m/s^8 := by field_simp
    _ ≤ _ := hpow 6 8 (by decide)
  have e : H * L + m/s^6 + H + H*s^6 ≤ 4*(m/s^6) := by
    linarith only [a,b,hsH.trans (hpow 6 20 (by decide))]
  have mid : 2 * A * (H * L + m/s^6 + H + H*s^6) + 5 * A * H * (s^6)^2 ≤
      13 * (m/s^5) := calc
    _ = 2 * A * (H * L + m/s^6 + H + H*s^6) + 5 * A * (H * (s^6)^2) := by ring
    _ ≤ 2 * s * (4 * (m/s^6)) + 5 * s * (m/s^6) := by gcongr
    _ = _ := by field_simp; ring
  rw [mul_assoc (m^2) angleCount, mul_comm heavyRed m,
      mul_assoc m heavyRed]
  calc
    _ ≤ 4 * count * (m^2 * (m/s^5) + m^3/s^5 + m * (m^2/s^5) +
            m^2 * (13 * (m/s^5))) := by gcongr
    _ ≤ 4 * (m*s) * (m^2 * (m/s^5) + m^3/s^5 + m * (m^2/s^5) +
            m^2 * (13 * (m/s^5))) := by gcongr
    _ = 64 * m^4/s^4 := by field_simp; ring
    _ < s^2 * m^4/s^4 := by
      have : 64 < s^2 := by nlinarith only [hs]
      gcongr
    _ = (m/s * m)^2 := by field_simp
    _ ≤ _ := by gcongr

#print axioms pack
#print axioms packSize
#print axioms bundleEstimate
#print axioms rareEdgeBound
#print axioms checkScale
end ProjectedCount
