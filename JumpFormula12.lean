import Liu12
import JumpSign12
import Paper.Sections.PhysicalCriterion

/-! Reduction of the H¹-a.e. Liu criterion to a scalar jump formula.
The hypotheses explicitly include the jump part of conservation and
the scalar BV chain rule for physical entropy. Neither the existence
of a BV trace decomposition nor a general entropy chain rule is asserted. -/
noncomputable section
open MeasureTheory Set Metric
namespace Glass.JumpSign12
open New12

variable {γ L T ρ : ℝ} {u v p : State} {s a b : ℝ} {U : Path}

/-- The normal is oriented with nonnegative spatial component b.
Conservation rules out a horizontal interface, including before division
by b. The contact branch permits speed zero. -/
theorem normal_test (hg : 1 < γ) (hu : Physical γ u) (hv : Physical γ v)
    (hne : u ≠ v) (hb : 0 ≤ b) (hn : a ≠ 0 ∨ b ≠ 0)
    (hrh : a • (v-u) + b • (flux γ v - flux γ u) = 0) :
    let s := -a/b
    0 < b ∧ s • (v-u) = flux γ v - flux γ u ∧
    (0 ≤ a * (entropy γ v - entropy γ u) ↔
      s = 0 ∨ Liu γ u s (Real.log (pressure γ v)-Real.log (pressure γ u))) ∧
    (0 ≤ a * (entropy γ v - entropy γ u) ↔
      ∀ E Q, EntropyPair γ E Q → Q v-Q u ≤ s*(E v-E u)) := by
  intro s
  have hpos : 0 < b := by
    refine hb.lt_of_ne fun he => ?_
    rw [← he,zero_smul,add_zero] at hrh
    exact (smul_ne_zero (hn.resolve_right (not_not.mpr he.symm)) (sub_ne_zero.mpr hne.symm)) hrh
  have hr : s • (v-u) = flux γ v - flux γ u := by
    have h : b • (flux γ v - flux γ u) = -(a • (v-u)) := by
      rw [eq_neg_iff_add_eq_zero,add_comm]
      exact hrh
    calc
      _ = b⁻¹ • -(a • (v-u)) := by rw [← neg_smul,smul_smul,mul_comm,← div_eq_mul_inv]
      _ = _ := by rw [← h,inv_smul_smul₀ hpos.ne']
  have eq : 0 ≤ a * (entropy γ v - entropy γ u) ↔
      0 ≤ -s * (entropy γ v - entropy γ u) := by
    unfold s
    rw [neg_div,neg_neg,div_mul_eq_mul_div]
    rw [le_div_iff₀ hpos,zero_mul]
  have ha := eq.trans (jump_all_pairs hg hu hv hr).symm
  refine ⟨hpos,hr,?_,ha⟩
  by_cases hs : s = 0
  · rw [eq,hs]
    simp
  rw [or_iff_right hs,(liu_entropy hg hu hv hne hs hr).1]
  exact ha

/-- Euclidean Hausdorff length transported to time-space coordinates.
No local finiteness of this measure on a jump set is presumed. -/
def lengthOn (J : Set (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.map (fun z : EuclideanSpace ℝ (Fin 2) => (z 0,z 1))
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))).restrict J

structure JumpFormula (γ L T : ℝ) (U : Path) (J : Set (ℝ × ℝ))
    (l r : ℝ × ℝ → State) (a b : Test) : Prop where
  inside : ∀ᵐ z ∂lengthOn J, z ∈ strip L T
  normal : ∀ᵐ z ∂lengthOn J, Physical γ (l z) ∧ Physical γ (r z) ∧ l z ≠ r z ∧
    0 ≤ b z ∧ (a z ≠ 0 ∨ b z ≠ 0) ∧
    a z • (r z - l z) + b z • (flux γ (r z) - flux γ (l z)) = 0
  finite : Integrable (fun z => a z * (entropy γ (r z) - entropy γ (l z))) (lengthOn J)
  chainRule : ∀ φ, IsTest L T φ →
    -(weak L T U (entropy γ) (fun _ => 0) φ) =
      ∫ z, (a z * (entropy γ (r z) - entropy γ (l z))) * φ z ∂lengthOn J

theorem admissible_iff_liu_of_jump_formula (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hm : StripMeasurable L T U)
    (hw : ∀ i : Fin 3, ∀ φ : Test, IsTest L T φ →
      weak L T U (fun u => u i) (fun u => flux γ u i) φ = 0)
    {J : Set (ℝ × ℝ)} {l r : ℝ × ℝ → State} {a b : Test}
    (hj : JumpFormula γ L T U J l r a b) :
    Admissible γ L T U ↔ ∀ᵐ z ∂lengthOn J, let s := -a z / b z
      s = 0 ∨ Liu γ (l z) s (Real.log (pressure γ (r z))-Real.log (pressure γ (l z))) := by
  constructor
  · intro hu
    have hs := positive_of_tests (L := L) (T := T) hj.finite hj.inside (by
      intro φ hφ hp
      rw [← hj.chainRule φ hφ,neg_nonneg]
      simpa only [weak,zero_mul,add_zero] using entropy_distribution hg hu hφ hp)
    filter_upwards [hs,hj.normal] with z hz h
    obtain ⟨hl,hr,hne,hn,hn',he⟩ := h
    exact (normal_test hg hl hr hne hn hn' he).2.2.1.mp hz
  intro h
  apply admissible_of_physical_weak hg hL hT hr hk hb hm
  refine ⟨hw,?_⟩
  intro φ hφ hp
  rw [← neg_nonneg, hj.chainRule φ hφ]
  apply integral_nonneg_of_ae
  filter_upwards [h,hj.normal] with z hz hd
  obtain ⟨hl,hr,hne,hn,hn',he⟩ := hd
  exact mul_nonneg ((normal_test hg hl hr hne hn hn' he).2.2.1.mpr hz) (hp z)

end Glass.JumpSign12
