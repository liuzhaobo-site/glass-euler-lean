import Paper.Sections.Simple
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! §6.2. A maximum principle for two fields followed along
backward characteristic segments, with the abscissa as parameter. -/
open Real Set Filter
open scoped Topology
namespace Glass.Tilt

abbrev Plane := ℝ × ℝ

def Along (K : Set Plane) (f : Plane → ℝ) (p : Plane) (d : ℝ) : Prop :=
  ∃ τ : ℝ → ℝ, τ p.1 = p.2 ∧ (∀ᶠ x in 𝓝[<] p.1, (x,τ x) ∈ K) ∧
    HasDerivWithinAt (fun x => f (x,τ x)) d (Iio p.1) p.1

variable {K B : Set Plane} {W : Bool → Plane → ℝ} {L : ℝ}

private theorem left_nonneg {x d : ℝ} {f : ℝ → ℝ}
    (hd : HasDerivWithinAt f d (Iio x) x)
    (hm : ∀ᶠ y in 𝓝[<] x, f y ≤ f x) : 0 ≤ d := by
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (show x ∉ Iio x from lt_irrefl x)).mp hd)
  filter_upwards [hm,self_mem_nhdsWithin] with y hy hy'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hy) (sub_nonpos.mpr (le_of_lt hy'))

theorem two_maximum (hk : IsCompact K) (hw : ∀ i, ContinuousOn (W i) K)
    (hb : ∀ i, ∀ p ∈ K, p ∈ B → W i p ≤ 0)
    (hd : ∀ i, ∀ p ∈ K, p ∉ B → 0 < W i p → W (!i) p ≤ W i p →
      ∃ d, Along K (W i) p d ∧ d ≤ L * W i p) :
    ∀ i, ∀ p ∈ K, W i p ≤ 0 := by
  intro i₀ p₀ hp₀
  by_contra! hpos
  let F (i : Bool) (p : Plane) := exp (-(L+1)*p.1) * W i p
  have hc (i : Bool) : ContinuousOn (F i) K :=
    (show Continuous (fun p : Plane => exp (-(L+1)*p.1)) by fun_prop).continuousOn.mul (hw i)
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn ⟨p₀,hp₀⟩ (show
    ContinuousOn (fun p => max (F false p) (F true p)) K from (hc false).sup (hc true))
  obtain ⟨i,hi⟩ : ∃ i, max (F false p) (F true p) = F i p := by
    rcases le_total (F false p) (F true p) with h|h
    · exact ⟨true,max_eq_right h⟩
    · exact ⟨false,max_eq_left h⟩
  have hm' (j) (z) (hz : z ∈ K) : F j z ≤ F i p := by
    rw [← hi]
    refine le_trans ?_ (hm hz)
    cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hpos' : 0 < W i p := by
    have h : 0 < F i p := (mul_pos (exp_pos _) hpos).trans_le (hm' i₀ p₀ hp₀)
    exact pos_of_mul_pos_right h (exp_pos _).le
  have ha : W (!i) p ≤ W i p := le_of_mul_le_mul_left (hm' (!i) p hp) (exp_pos _)
  obtain ⟨d,⟨τ,he,hstay,hder⟩,hbound⟩ :=
    hd i p hp (fun h => (hb i p hp h).not_gt hpos') hpos' ha
  have hmul := (((hasDerivAt_id' p.1).const_mul (-(L+1))).exp.hasDerivWithinAt).mul hder
  have hnd := left_nonneg hmul (by
    filter_upwards [hstay] with y hy
    change F i (y,τ y) ≤ F i (p.1,τ p.1)
    rw [he]
    exact hm' i _ hy)
  simp only [he,Prod.mk.eta,mul_one] at hnd
  have hneg := mul_neg_of_pos_of_neg (exp_pos (-(L+1)*p.1))
    (show d - (L+1)*W i p < 0 by linarith only [hpos',hbound])
  linarith only [hnd,hneg]

end Glass.Tilt
