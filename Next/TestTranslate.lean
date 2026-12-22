import Paper.Sections.SpatialTest
import Paper.Sections.JoinTest

open Set MeasureTheory Function
open scoped ContDiff
namespace Glass

variable {L T : ℝ} {φ : Test}

theorem test_translate_nonneg (hφ : IsTest L T φ) :
    ∃ ψ : Test, IsTest L T ψ ∧ (∀ z, 0 ≤ ψ z) ∧
      IsTest L T (φ + ψ) ∧ ∀ z, 0 ≤ (φ + ψ) z := by
  obtain ⟨V,ho,hv,hc⟩ := normal_exists_closure_subset
    (isClosed_tsupport φ) (isOpen_Ioo.prod isOpen_Ioo) hφ.2.2
  obtain ⟨g,hd,hr,hs,he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho (isClosed_tsupport φ) hv
  obtain ⟨M,hM⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  let ψ : Test := fun z => |M| * g z
  have hj : ContDiff ℝ ∞ ψ := contDiff_const.mul hd
  have hp (z) : 0 ≤ ψ z := mul_nonneg (abs_nonneg M) (hr (mem_range_self z)).1
  have hsub : support ψ ⊆ V := by
    rw [← hs]
    exact fun _ h => right_ne_zero_of_mul h
  have htest (f : Test) (hf : ContDiff ℝ ∞ f) (hv' : support f ⊆ V) :
      IsTest L T f := by
    have hx : tsupport f ⊆ strip L T := (closure_mono hv').trans hc
    exact ⟨hf,(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
      (hx.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),hx⟩
  refine ⟨ψ,htest _ hj hsub,hp,htest _ (hφ.1.add hj) ?_,?_⟩
  · intro z hz
    by_cases h : φ z = 0
    · exact hsub (show ψ z ≠ 0 by simpa [mem_support,h] using hz)
    · exact hv (subset_closure h)
  intro z
  rw [Pi.add_apply]
  by_cases h : φ z = 0
  · rw [h,zero_add]
    exact hp z
  have hn : |φ z| ≤ |M| := (hM z).trans (le_abs_self _)
  simp only [ψ,(he z).mp (subset_closure h),mul_one]
  linarith [neg_le_abs (φ z)]

theorem weak_test_add {ψ : Test} {U : Path} {E Q : State → ℝ}
    (hφ : IsTest L T φ) (hψ : IsTest L T ψ)
    (h : IntegrableOn (weakFn U E Q φ) (strip L T))
    (h' : IntegrableOn (weakFn U E Q ψ) (strip L T)) :
    weak L T U E Q (φ + ψ) = weak L T U E Q φ + weak L T U E Q ψ := by
  refine Eq.trans ?_ (integral_add h h')
  apply integral_congr_ae
  filter_upwards with z
  simp only [fderiv_add (hφ.1.differentiable (by simp) z)
    (hψ.1.differentiable (by simp) z),add_apply]
  ring

end Glass
