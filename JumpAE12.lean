import JumpFront12
import JumpFormula12

/-! Direct necessity on every approximate jump. For the converse
only a scalar trace identity is required. Hausdorff measure here is
the Euclidean one-dimensional measure in coordinate form. -/
noncomputable section
open MeasureTheory Set Filter Metric
namespace Glass.JumpSign12
open New12
variable {γ L T ρ : ℝ} {u v p : State} {U : Path} {z : ℝ × ℝ} {φ : Test}

def horizontal (u v : State) : Path := fun t _ => if t < 1 then u else v

theorem horizontal_weak (hφ : IsTest 2 2 φ) (u v : State) (E Q : State → ℝ) :
    weak 2 2 (horizontal u v) E Q φ = -(∫ x, (E v-E u) * φ (1,x) ∂dx 2) := by
  let S : Set (ℝ × ℝ) := Ico 1 2 ×ˢ Ioo 0 2
  have hS : MeasurableSet S := measurableSet_Ico.prod measurableSet_Ioo
  have hsub : S ⊆ strip 2 2 := Set.prod_mono (Ico_subset_Ioo_left (by norm_num)) le_rfl
  let f := fun y : ℝ × ℝ => E u * fderiv ℝ φ y (1,0) + Q u * fderiv ℝ φ y (0,1)
  let g := fun y : ℝ × ℝ => (E v-E u) * fderiv ℝ φ y (1,0) + (Q v-Q u)*fderiv ℝ φ y (0,1)
  have hi (d : ℝ × ℝ) : Integrable (fun y => fderiv ℝ φ y d) := by
    exact ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ d)
  have hf : Integrable f := ((hi (1,0)).const_mul _).add ((hi (0,1)).const_mul _)
  have hg : Integrable g := ((hi (1,0)).const_mul _).add ((hi (0,1)).const_mul _)
  have hc : (∫ y in strip 2 2, f y) = 0 := const_zero hφ u E Q
  have ht : (∫ y in S, g y) = -(∫ x, (E v-E u) * φ (1,x) ∂dx 2) :=
    (constant_tail (by norm_num : (0:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 2)
      hφ (E v-E u) (Q v-Q u)).2
  calc
    _ = ∫ y in strip 2 2, f y + S.indicator g y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet (strip 2 2) from
        measurableSet_Ioo.prod measurableSet_Ioo)] with y hy
      by_cases h : y.1 < 1
      · have hn : y ∉ S := fun e => (not_le.mpr h) e.1.1
        simp only [horizontal,ite_eq_left h,indicator_of_notMem hn,add_zero,f]
      have hs : y ∈ S := ⟨⟨le_of_not_gt h,hy.1.2⟩,hy.2⟩
      simp only [horizontal,ite_eq_right h,indicator_of_mem hs,f,g]
      ring
    _ = _ := by
      rw [integral_add hf.integrableOn (hg.indicator hS).integrableOn,hc,zero_add,
        integral_indicator hS,Measure.restrict_restrict hS,inter_eq_self_of_subset_left hsub,ht]

theorem no_horizontal (hg : 1 < γ) (ha : Admissible γ L T U) (hb : Budget L T p ρ U)
    (hz : z ∈ strip L T) (hj : Tangent U z (horizontal u v)) : u = v := by
  obtain ⟨ψ,hψ,hn,he⟩ := centre_test
  have hp := line_pos hψ hn he (fun x => (1,x)) (by fun_prop) rfl (fun _ hy => hy.2)
  ext i
  have h := (tangent_laws hg ha hb hz hj).1 i ψ hψ
  rw [horizontal_weak hψ,integral_const_mul,neg_eq_zero,mul_eq_zero] at h
  exact (sub_eq_zero.mp (h.resolve_right hp.ne')).symm

/-- A pointwise condition is imposed H¹-almost everywhere, with a
single exceptional set valid for every possible oriented tangent. -/
def LiuAE (γ L T : ℝ) (U : Path) : Prop :=
  ∀ᵐ z ∂lengthOn univ, z ∈ strip L T →
    (∀ u v : State, Tangent U z (horizontal u v) → u = v) ∧
    ∀ (u v : State) (s : ℝ), Physical γ u → Physical γ v → u ≠ v →
      Tangent U z (frontPath s (1-s) u v) →
      s • (v-u) = flux γ v - flux γ u ∧
      (s = 0 ∨ Liu γ u s (Real.log (pressure γ v)-Real.log (pressure γ u)))

theorem admissible_liu_ae (hg : 1 < γ) (ha : Admissible γ L T U) (hb : Budget L T p ρ U) :
    LiuAE γ L T U := by
  exact Eventually.of_forall fun _ hz => ⟨fun _ _ => no_horizontal hg ha hb hz,
    fun _ _ _ => tangent_liu hg ha hb hz⟩

/-- The only unproved analytic input here is a scalar jump formula.
The supplied jump traces must be actual approximate limits. The weight
is nonnegative (normally 1 / √(1+s²) up to normalization). -/
def ScalarJumpIdentity (γ L T : ℝ) (U : Path) : Prop :=
  ∃ (J : Set (ℝ × ℝ)) (l r : ℝ × ℝ → State) (s d : Test),
    (∀ᵐ z ∂lengthOn J, z ∈ strip L T ∧ Physical γ (l z) ∧ Physical γ (r z) ∧
      l z ≠ r z ∧ 0 ≤ d z ∧ Tangent U z (frontPath (s z) (1-s z) (l z) (r z))) ∧
    ∀ φ, IsTest L T φ → -(weak L T U (entropy γ) (fun _ => 0) φ) =
      ∫ z, d z * (-s z * (entropy γ (r z) - entropy γ (l z))) * φ z ∂lengthOn J

theorem admissible_iff_liu_ae (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (hm : StripMeasurable L T U)
    (hw : ∀ i : Fin 3, ∀ φ : Test, IsTest L T φ →
      weak L T U (fun u => u i) (fun u => flux γ u i) φ = 0)
    (hjump : ScalarJumpIdentity γ L T U) :
    Admissible γ L T U ↔ LiuAE γ L T U := by
  refine ⟨fun h => admissible_liu_ae hg h hb,?_⟩
  intro h
  apply admissible_of_physical_weak hg hL hT hr hk hb hm
  refine ⟨hw,?_⟩
  intro φ hφ hp
  obtain ⟨J,l,r,s,d,hj,he⟩ := hjump
  have hs : lengthOn J ≤ lengthOn univ := by
    unfold lengthOn
    rw [Measure.restrict_univ]
    exact Measure.restrict_le_self
  rw [← neg_nonneg,he φ hφ]
  apply integral_nonneg_of_ae
  filter_upwards [ae_mono hs h,hj] with z hu hz
  obtain ⟨hi,hl,hr,hne,hd,ht⟩ := hz
  obtain ⟨ha,hh⟩ := (hu hi).2 _ _ _ hl hr hne ht
  refine mul_nonneg (mul_nonneg hd ?_) (hp z)
  by_cases h₀ : s z = 0
  · simp [h₀]
  exact (jump_all_pairs hg hl hr ha).mp
    ((liu_entropy hg hl hr hne h₀ ha).1.mp (hh.resolve_left h₀))

end Glass.JumpSign12
