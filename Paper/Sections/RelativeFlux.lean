import Paper.Sections.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Relative entropy against a constant reference state, for the
contracting cone argument of §3.2. -/
noncomputable section
open Set
open scoped ContDiff
namespace Glass

def relativeEntropy (γ : ℝ) (u v : State) :=
  entropy γ u - entropy γ v + fderiv ℝ (entropy γ) u (v - u)

def relativeFlux (γ : ℝ) (u v : State) :=
  fderiv ℝ (entropy γ) u (flux γ v - flux γ u)

variable {γ : ℝ} {u v : State}

theorem physical_open (hγ : 1 < γ) : IsOpen {u | Physical γ u} := by
  simp only [physical_internal hγ, ofPred_and]
  exact (isOpen_lt continuous_const
    (EuclideanSpace.proj 0 : State →L[ℝ] ℝ).continuous).inter
    (isOpen_lt continuous_const internal_smooth.continuous)

theorem pressure_smooth (γ : ℝ) :
    ContDiffOn ℝ ∞ (pressure γ) {u | Physical γ u} := by
  have ht : ContDiffOn ℝ ∞ (fun u : State => u 0) {u | Physical γ u} :=
    (EuclideanSpace.proj 0 : State →L[ℝ] ℝ).contDiff.contDiffOn
  rw [show pressure γ = fun u : State => (γ-1) / u 0 * internalEnergy u
    from funext (pressure_internal γ)]
  simp only [div_eq_mul_inv]
  exact (contDiffOn_const.mul (ht.inv fun _ h => h.1.ne')).mul internal_smooth.contDiffOn

theorem flux_smooth (γ : ℝ) :
    ContDiffOn ℝ ∞ (flux γ) {u | Physical γ u} := by
  have hv : ContDiffOn ℝ ∞ (fun u : State => u 1) {u | Physical γ u} :=
    (EuclideanSpace.proj 1 : State →L[ℝ] ℝ).contDiff.contDiffOn
  apply (contDiffOn_piLp _).mpr
  intro i
  fin_cases i
  · exact hv.neg
  · exact pressure_smooth γ
  · exact (pressure_smooth γ).mul hv

theorem relativeFlux_eq (hγ : 1 < γ) (hu : Physical γ u) (v : State) :
    relativeFlux γ u v =
      (internalEnergy u)⁻¹ * ((pressure γ v - pressure γ u) * (v 1 - u 1)) := by
  rw [relativeFlux, entropy_fderiv_apply hγ hu]
  change (γ - 1) * (u 0)⁻¹ * (-v 1 - -u 1) + (internalEnergy u)⁻¹ *
    (pressure γ v * v 1 - pressure γ u * u 1 - u 1 * (pressure γ v - pressure γ u)) = _
  rw [pressure_internal γ u]
  have he := ((physical_internal hγ).mp hu).2
  have ht := hu.1
  field_simp
  ring

theorem relative_pair (hγ : 1 < γ) (u : State) :
    EntropyPair γ (relativeEntropy γ u) (relativeFlux γ u) := by
  let A := fderiv ℝ (entropy γ) u
  have hE : relativeEntropy γ u = fun v => entropy γ u - entropy γ v + (A v - A u) := by
    funext v
    rw [relativeEntropy, map_sub]
  have hQ : relativeFlux γ u = fun v => A (flux γ v) - A (flux γ u) := by
    funext v
    rw [relativeFlux, map_sub]
  rw [hE, hQ]
  refine ⟨(contDiffOn_const.sub (entropy_smooth hγ)).add
    (A.contDiff.contDiffOn.sub contDiffOn_const),
    (A.contDiff.comp_contDiffOn (flux_smooth γ)).sub contDiffOn_const,
    ⟨physical_convex hγ, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    have h := (neg_entropy_convex hγ).2 hx hy ha hb hab
    simp only [map_add, map_smul, smul_eq_mul] at h ⊢
    linarith only [h, congrArg (fun z => z * (entropy γ u - A u)) hab]
  · intro v hv
    have hs := ((entropy_smooth hγ).contDiffAt
      ((physical_open hγ).mem_nhds hv)).differentiableAt (by simp)
    have he := (hs.hasFDerivAt.const_sub (entropy γ u)).add
      ((A.hasFDerivAt (x := v)).sub_const (A u))
    have hq := (A.hasFDerivAt.comp v (flux_diff hv).hasFDerivAt).sub_const (A (flux γ u))
    change fderiv ℝ (fun w => (A ∘ flux γ) w - A (flux γ u)) v =
      (fderiv ℝ ((fun w => entropy γ u - entropy γ w) + (fun w => A w - A u)) v).comp _
    rw [hq.fderiv, he.fderiv, ContinuousLinearMap.add_comp, ContinuousLinearMap.neg_comp,
      entropy_flux_zero hγ hv, neg_zero, zero_add]

theorem relative_distribution {L T : ℝ} {U : Path} (hγ : 1 < γ)
    (hU : Admissible γ L T U) (u : State) {φ : Test} (hφ : IsTest L T φ)
    (hpos : ∀ z, 0 ≤ φ z) :
    0 ≤ weak L T U (relativeEntropy γ u) (relativeFlux γ u) φ :=
  hU.2.2.2 _ _ (relative_pair hγ u) φ hφ hpos

/-- A single speed bound works for every reference and comparison state in K. -/
theorem relativeFlux_bound (hγ : 1 < γ) {K : Set State}
    (hK : IsCompact K) (hphys : K ⊆ {u | Physical γ u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ K, ∀ v ∈ K, |relativeFlux γ u v| ≤ C * relativeEntropy γ u v := by
  obtain ⟨c, hc, hlow⟩ := entropy_coercive hγ hK hphys
  have hd : ContDiffOn ℝ 1 (pressure γ) {u | Physical γ u} :=
    (pressure_smooth γ).of_le (by decide)
  obtain ⟨M, hM⟩ := ((hd.locallyLipschitzOn (physical_convex hγ)).mono
    hphys).exists_lipschitzOnWith_of_compact hK
  have hi : ContinuousOn (fun u => (internalEnergy u)⁻¹) K :=
    internal_smooth.continuous.continuousOn.inv₀
      (fun _ hu => ((physical_internal hγ).mp (hphys hu)).2.ne')
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hi
  let D := (|B| + 1) * ((M : ℝ) + 1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D / c, div_pos hD hc, ?_⟩
  intro x hx y hy
  have he : |(internalEnergy x)⁻¹| ≤ |B| + 1 :=
    (hB _ hx).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  have hp : |pressure γ y - pressure γ x| ≤ ((M : ℝ) + 1) * ‖y - x‖ :=
    (hM.norm_sub_le hy hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hv : |y 1 - x 1| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 1
  rw [relativeFlux_eq hγ (hphys hx), abs_mul, abs_mul]
  calc
    _ ≤ (|B| + 1) * ((((M : ℝ) + 1) * ‖y - x‖) * ‖y - x‖) :=
        mul_le_mul he (mul_le_mul hp hv (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = D / c * (c * ‖y - x‖ ^ 2) := by unfold D; field_simp
    _ ≤ D / c * relativeEntropy γ x y :=
      mul_le_mul_of_nonneg_left (hlow x hx y hy) (div_pos hD hc).le

theorem relativeEntropy_nonneg (hγ : 1 < γ) (hu : Physical γ u) (hv : Physical γ v) :
    0 ≤ relativeEntropy γ u v := by
  have hsub : ({u, v} : Set State) ⊆ {w | Physical γ w} :=
    insert_subset hu (singleton_subset_iff.mpr hv)
  obtain ⟨_, hc, h⟩ := entropy_coercive hγ (isCompact_singleton.insert u) hsub
  exact (mul_nonneg hc.le (sq_nonneg _)).trans (h u (by simp) v (by simp))

theorem relativeEntropy_eq_zero_iff (hγ : 1 < γ)
    (hu : Physical γ u) (hv : Physical γ v) : relativeEntropy γ u v = 0 ↔ v = u := by
  constructor
  · intro he
    have hsub : ({u, v} : Set State) ⊆ {w | Physical γ w} :=
      insert_subset hu (singleton_subset_iff.mpr hv)
    obtain ⟨_, hc, h⟩ := entropy_coercive hγ (isCompact_singleton.insert u) hsub
    by_contra hne
    have hp := mul_pos hc (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
    exact hp.not_ge ((h u (by simp) v (by simp)).trans_eq he)
  · rintro rfl
    simp [relativeEntropy]

end Glass
