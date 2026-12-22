import Next.RetainedCubic
import Paper.Sections.SliceLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace Glass

/-- Remove a vanishing L¹ residual before taking the variation limit.
No amplitude or variation estimate on the residual is needed. -/
theorem cubic_limit {G E : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (ha : ∀ n x, |G n x| ≤ B)
    (hv : ∀ n, eVariationOn (G n) univ ≤ ENNReal.ofReal B)
    (hi : ∀ n, Integrable (E n) (dx 1))
    (hj : ∀ n, Integrable (fun x => G n x + E n x - f x) (dx 1))
    (he : Tendsto (fun n => ∫ x, |E n x| ∂dx 1) atTop (𝓝 0))
    (ht : Tendsto (fun n => ∫ x, |G n x + E n x - f x| ∂dx 1) atTop (𝓝 0)) :
    ∃ g : ℝ → ℝ, f =ᵐ[dx 1] g ∧ (∀ x ∈ Ioo 0 1, |g x| ≤ B) ∧
      eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal B := by
  have hsub (n : ℕ) (x : ℝ) : G n x + E n x - f x - E n x = G n x - f x := by abel
  have hI (n) : Integrable (G n - f) (dx 1) :=
    ((hj n).sub (hi n)).congr (ae_of_all _ (hsub n))
  have hL : Tendsto (fun n => ∫ x, ‖(G n - f) x‖ ∂dx 1) atTop (𝓝 0) := by
    have h := ht.add he
    rw [zero_add] at h
    refine squeeze_zero (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_ h
    intro n
    rw [← integral_add (hj n).abs (hi n).abs]
    refine integral_mono (hI n).norm ((hj n).abs.add (hi n).abs) ?_
    intro x
    change ‖G n x - f x‖ ≤ |G n x + E n x - f x| + |E n x|
    rw [Real.norm_eq_abs,← hsub n x]
    exact abs_sub _ _
  have hm : TendstoInMeasure (dx 1) G atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    have h := ENNReal.tendsto_ofReal hL
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact (ofReal_integral_norm_eq_lintegral_enorm (hI n)).trans
      (eLpNorm_one_eq_lintegral_enorm (hI n).aestronglyMeasurable).symm
  obtain ⟨σ,_,hσ⟩ := hm.exists_seq_tendsto_ae
  choose g hg hg' using fun x => along_limit (isCompact_Icc (a := -B) (b := B))
    (fun n => G (σ n) x) (fun n => abs_le.mp (ha _ _))
  refine ⟨g,?_,fun x _ => abs_le.mpr (hg x),?_⟩
  · filter_upwards [hσ] with x hx
    exact tendsto_nhds_unique (hx.mono_left along_le) (hg' x)
  by_contra! h
  obtain ⟨n,hn⟩ := (eVariationOn.lowerSemicontinuous_aux (F := fun n => G (σ n))
    (fun x _ => hg' x) h).exists
  exact hn.not_ge ((eVariationOn.mono _ (subset_univ _)).trans (hv (σ n)))

/-- The two finite shock graphs may have different vertex sets at every
resolution. Their limiting scalar gain has the same cubic bound on the
sum of its amplitude and variation as the projected graphs. -/
theorem retained_limit {γ R : ℝ} (hg : 1 < γ) (hR : R ≤ 1/2)
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)]
    (A : ∀ n, ShockGraph (ι n)) (D : ∀ n, ShockGraph (κ n))
    (ha : ∀ n i, 0 < (A n).l i → (A n).x ((A n).dst i) ≤ (A n).x i)
    (hd : ∀ n i, 0 < (D n).l i → (D n).x i ≤ (D n).x ((D n).dst i))
    (hb : ∀ n, (A n).births + (D n).births ≤ R)
    {E : ℕ → ℝ → ℝ} {f : ℝ → ℝ} :
    let G := fun n y => (A n).gain γ y + (D n).gain γ y
    (∀ n, Integrable (E n) (dx 1)) →
    (∀ n, Integrable (fun x => G n x + E n x - f x) (dx 1)) →
    Tendsto (fun n => ∫ x, |E n x| ∂dx 1) atTop (𝓝 0) →
    Tendsto (fun n => ∫ x, |G n x + E n x - f x| ∂dx 1) atTop (𝓝 0) →
    ∃ g : ℝ → ℝ, f =ᵐ[dx 1] g ∧
      (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |g x|) + eVariationOn g (Ioo 0 1) ≤
        ENNReal.ofReal (16*shockCoeff γ * R^3) := by
  intro G hi hj he ht
  let b := 4*shockCoeff γ * R^3
  have h₁ (n) := (le_add_of_nonneg_right (D n).births_nonneg).trans (hb n)
  have h₂ (n) := (le_add_of_nonneg_left (A n).births_nonneg).trans (hb n)
  have h₀ := (A 0).births_nonneg.trans (h₁ 0)
  have hp := shockCoeff_pos hg
  have hk : 0 ≤ b := by unfold b; positivity
  have hG (n) : (∀ x, |G n x| ≤ b+b) ∧ eVariationOn (G n) univ ≤ ENNReal.ofReal (b+b) := by
    obtain ⟨ma,va⟩ := retained_gain hg hR (A n).dst (A n).l (A n).t (A n).x
      (A n).nonneg (A n).later (h₁ n) (Or.inr (ha n))
    obtain ⟨md,vd⟩ := retained_gain hg hR (D n).dst (D n).l (D n).t (D n).x
      (D n).nonneg (D n).later (h₂ n) (Or.inl (hd n))
    refine ⟨fun x => (abs_add_le _ _).trans (add_le_add (ma x) (md x)),?_⟩
    rw [ENNReal.ofReal_add hk hk]
    exact (scalar_tv_add ((A n).gain γ) ((D n).gain γ) _).trans (add_le_add va vd)
  obtain ⟨g,hfg,hg',hv⟩ := cubic_limit (G := G) (fun n => (hG n).1)
    (fun n => (hG n).2) hi hj he ht
  refine ⟨g,hfg,?_⟩
  rw [show 16*shockCoeff γ * R^3 = (b+b)+(b+b) by unfold b; ring,
    ENNReal.ofReal_add (add_nonneg hk hk) (add_nonneg hk hk)]
  exact add_le_add (iSup_le fun x => iSup_le fun hx => ENNReal.ofReal_le_ofReal (hg' x hx)) hv

end Glass
