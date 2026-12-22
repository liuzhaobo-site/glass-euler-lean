import Paper.Sections.WeakConstant
import Paper.Sections.WeakMoment
import Paper.Sections.MeanTime
import Paper.Sections.SliceFlux

/-! Recover interval balances from the weak conservation laws, without point traces. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace Glass

variable {L T γ h : ℝ} {U : Path}

theorem weak_primitive {f g : ℝ → ℝ} (hL : 0 < L)
    (hf : Integrable f (dx L)) (hg : Integrable g (dx L))
    (hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 L →
      (∫ x, f x * ψ x ∂dx L) = ∫ x, g x * deriv ψ x ∂dx L) :
    ∃ c : ℝ, ∀ᵐ x ∂dx L, g x + (∫ y in (0:ℝ)..x, f y) = c := by
  let P := fun x => ∫ y in (0:ℝ)..x, f y
  have hi : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr hf
  have ha : AbsolutelyContinuousOnInterval P 0 L :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc := ha.continuousOn
  rw [uIcc_of_le hL.le] at hc
  have hp : Integrable P (dx L) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply weak_constant hL (hg.add hp)
  intro ψ hψ hpc hps
  have hac : AbsolutelyContinuousOnInterval ψ 0 L :=
    (hψ.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have h₀ : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl (0:ℝ)) (hps h).1)
  have h₁ : ψ L = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl L) (hps h).2)
  have he : (∫ x in (0:ℝ)..L, deriv P x * ψ x) = ∫ x in (0:ℝ)..L, f x * ψ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx hx'
    exact congrArg (fun z => z * ψ x) (hx (uIoc_subset_uIcc hx') 0 left_mem_uIcc).deriv
  have hpart := ha.integral_mul_deriv_eq_deriv_mul hac
  rw [he,h₁,h₀,mul_zero,mul_zero,sub_zero,zero_sub,
    intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at hpart
  have hd := hψ.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := hpc.deriv.exists_bound_of_continuous hd
  have hb : ∀ᵐ x ∂dx L, ‖deriv ψ x‖ ≤ B := Eventually.of_forall hB
  change (∫ x, (g x + P x) * deriv ψ x ∂dx L) = 0
  simp_rw [add_mul]
  rw [integral_add (hg.mul_bdd hd.aestronglyMeasurable hb)
    (hp.mul_bdd hd.aestronglyMeasurable hb), ← hw ψ hψ hpc hps]
  exact add_eq_zero_iff_eq_neg.mpr (by unfold dx; rw [hpart, neg_neg])

theorem primitive_increment {f g : ℝ → ℝ} (hL : 0 < L) (hh : 0 < h)
    (hf : Integrable f (dx L)) (hg : Integrable g (dx L))
    (hw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo 0 L →
      (∫ x, f x * ψ x ∂dx L) = ∫ x, g x * deriv ψ x ∂dx L) :
    ∀ᵐ x ∂dx (L-h), (∫ y in x..x+h, f y) = g x - g (x+h) := by
  obtain ⟨c,hc⟩ := weak_primitive hL hf hg hw
  have hs : Ioo 0 (L-h) ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self _ hh.le)
  have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) := fun _ hx =>
    ⟨add_pos hx.1 hh,lt_sub_iff_add_lt.mp hx.2⟩
  have hi : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr hf
  have hi' (x : ℝ) (hx : x ∈ Ioo 0 L) : IntervalIntegrable f volume 0 x :=
    hi.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hL.le]; exact Ioo_subset_Icc_self hx))
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset hs hc,
    ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hc]
    with x hx h₀ h₁
  rw [← intervalIntegral.integral_interval_sub_left (hi' _ (hm hx)) (hi' _ (hs hx))]
  linarith

theorem mean_increment (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hh : 0 < h)
    (hu : Admissible γ L T U) (hc : TimeContinuous L T U)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ∀ᵐ x ∂dx (L-h), rightMean h (U t) x - rightMean h (U s) x =
      h⁻¹ • (fluxTime γ U s t x - fluxTime γ U s t (x+h)) := by
  let F : Profile := fun x => U t x - U s x
  let G := fluxTime γ U s t
  have hF : Integrable F (dx L) := (hc t ht).1.sub (hc s hs).1
  have hG : Integrable G (dx L) := fluxTime_integrable hu hs ht hst
  have he (i : Fin 3) : ∀ᵐ x ∂dx (L-h),
      (∫ y in x..x+h, F y i) = G x i - G (x+h) i := by
    let A := (EuclideanSpace.proj i : State →L[ℝ] ℝ)
    apply primitive_increment hL hh (A.integrable_comp hF) (A.integrable_comp hG)
    intro ψ hp hpc hps
    obtain ⟨B,hB⟩ := hpc.exists_bound_of_continuous hp.continuous
    have hb : ∀ᵐ x ∂dx L, ‖ψ x‖ ≤ B := Eventually.of_forall hB
    have hh' (r : ℝ) (hr : r ∈ Icc 0 T) :
        Integrable (fun x => U r x i * ψ x) (dx L) :=
      (A.integrable_comp (hc r hr).1).mul_bdd hp.continuous.aestronglyMeasurable hb
    change (∫ x, (U t x i - U s x i) * ψ x ∂dx L) = _
    simp_rw [sub_mul]
    rw [integral_sub (hh' t ht) (hh' s hs)]
    exact (weak_moment hg hT hu hc i ψ hp hpc hps hs ht hst).trans
      (fluxTime_swap hu i ψ hp hs ht hst)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr he] with x hx hx'
  have hi (r : ℝ) (hr : r ∈ Icc 0 T) : IntervalIntegrable (U r) volume x (x+h) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_add_of_nonneg_right hh.le)).mpr
      (IntegrableOn.mono_set (show IntegrableOn (U r) (Ioo 0 L) volume from (hc r hr).1)
        (Ioo_subset_Ioo hx.1.le (lt_sub_iff_add_lt.mp hx.2).le))
  rw [rightMean_interval hh.le, rightMean_interval hh.le, ← smul_sub,
    ← intervalIntegral.integral_sub (hi t ht) (hi s hs)]
  congr 1
  ext i
  have hFi : IntervalIntegrable F volume x (x+h) := (hi t ht).sub (hi s hs)
  exact ((EuclideanSpace.proj i : State →L[ℝ] ℝ).intervalIntegral_comp_comm hFi).symm.trans
    (hx' i)

end Glass

