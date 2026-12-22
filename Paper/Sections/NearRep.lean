import Paper.Sections.Variation
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! Representatives with the same pointwise amplitude budget and approximately
minimal variation. The projection is taken in the ambient Euclidean state space. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Glass

/-- Nearest point projection on a nonempty closed convex subset of State. -/
theorem state_retraction {K : Set State} (hn : K.Nonempty) (hs : IsClosed K)
    (hc : Convex ℝ K) :
    ∃ P : State → State, LipschitzWith 1 P ∧ (∀ x, P x ∈ K) ∧ ∀ x ∈ K, P x = x := by
  choose P hp hmin using exists_norm_eq_iInf_of_complete_convex hn hs.isComplete hc
  have bound (x y : State) (hy : y ∈ K) :
      inner ℝ (x - P x) (y - P x) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hc (hp x)).mp (hmin x) y hy
  refine ⟨P, LipschitzWith.of_dist_le_mul ?_, hp, ?_⟩
  · intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm_sub, dist_eq_norm_sub]
    have ha := bound x (P y) (hp y)
    have hb := bound y (P x) (hp x)
    have he := real_inner_self_eq_norm_sq (P x - P y)
    rw [← neg_sub (P x) (P y), inner_neg_right] at ha
    have hd : ‖P x - P y‖^2 ≤ inner ℝ (x-y) (P x - P y) := by
      rw [inner_sub_left] at ha hb he ⊢
      linarith only [ha,hb,he]
    have h := hd.trans (real_inner_le_norm _ _)
    by_contra! hgt
    have hlt := mul_lt_mul_of_pos_right hgt ((norm_nonneg _).trans_lt hgt)
    linarith only [h,hlt]
  · intro x hx
    have h := bound x x hx
    rw [real_inner_self_eq_norm_sq] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))).symm

/-- Select an almost-minimizing representative, then project all its values onto
the ball of radius equal to the essential amplitude. No exceptional values remain. -/
theorem near_rep {L ρ ε : ℝ} {p : State} {f : Profile}
    (hr : 0 < ρ) (he : 0 < ε) (h : Near L p ρ f) :
    ∃ g : Profile, SliceEq L f g ∧ ∃ a : ℝ, 0 ≤ a ∧ a ≤ ρ ∧
      (∀ x, ‖g x - p‖ ≤ a) ∧ eVariationOn g (Ioo 0 L) ≤ ENNReal.ofReal (ρ - a + ε) := by
  let A := eLpNorm (fun x => f x - p) ∞ (dx L)
  let a := A.toReal
  have hab : A + tv L f ≤ ENNReal.ofReal ρ := h.2
  have hA : A ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_right le_rfl).trans hab)
  have hv : tv L f ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_left le_rfl).trans hab)
  have hsum := ENNReal.toReal_mono ENNReal.ofReal_ne_top hab
  rw [ENNReal.toReal_add hA hv, ENNReal.toReal_ofReal hr.le] at hsum
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have har : a ≤ ρ := le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) hsum
  have hball : ∀ᵐ x ∂dx L, f x ∈ closedBall p a := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x => f x - p) (dx L)] with x hx
    have hle : ‖f x - p‖ₑ ≤ A := hx.trans eLpNormEssSup_le_eLpNorm_top
    rw [mem_closedBall,dist_eq_norm]
    simpa only [toReal_enorm] using ENNReal.toReal_mono hA hle
  have hv' : tv L f < ENNReal.ofReal (ρ - a + ε) := by
    rw [← ENNReal.toReal_lt_toReal hv ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.mpr har) he.le)]
    change a + (tv L f).toReal ≤ ρ at hsum
    linarith
  unfold tv at hv'
  obtain ⟨⟨g,hg⟩,hgv⟩ := iInf_lt_iff.mp hv'
  obtain ⟨P,hP,hmem,hfix⟩ := state_retraction
    (show (closedBall p a).Nonempty from ⟨p, mem_closedBall_self ha⟩)
    isClosed_closedBall (convex_closedBall p a)
  refine ⟨P ∘ g, ?_, a, ha, har, ?_, ?_⟩
  · unfold SliceEq at hg ⊢
    filter_upwards [hg,hball] with x hx hx'
    rw [Function.comp_apply, ← hx, hfix _ hx']
  · intro x
    rw [← dist_eq_norm]
    exact mem_closedBall.mp (hmem _)
  · have hvar := hP.lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_univ g (Ioo 0 L))
    rw [ENNReal.coe_one, one_mul] at hvar
    exact hvar.trans hgv.le

end Glass
