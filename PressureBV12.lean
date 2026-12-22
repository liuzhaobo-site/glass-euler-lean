import Paper.Sections.NearRep
import Paper.Sections.CoordSize
open Set Metric MeasureTheory Filter Real
open scoped ENNReal
noncomputable section
namespace Glass.New12

/-- Essential scalar variation, with the same null-set convention as `tv`. -/
def scalarTV (L : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ g : {g : ℝ → ℝ // f =ᵐ[dx L] g}, eVariationOn g.val (Ioo 0 L)

/-- The spatial log-pressure variation in (3.10) is bounded uniformly by
small conserved-state BV budget, including arbitrary null-set representatives. -/
theorem pressure_variation {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ L ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∀ f : Profile, Near L p ρ f →
        scalarTV L (fun x => log (pressure γ (f x))) ≤ ENNReal.ofReal (C*ρ) := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  let q : State → ℝ := fun u => log (pressure γ u)
  have hq : ContDiffOn ℝ 1 q {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)
  obtain ⟨J,hJ⟩ := ((hq.locallyLipschitzOn (physical_convex hg)).mono hball).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p r)
  refine ⟨r,2*((J:ℝ)+1),hr,by positivity,?_⟩
  intro L ρ hρ hρr f hf
  obtain ⟨g,he,a,ha,ha',hnear,hvar⟩ := near_rep hρ hρ hf
  have hg' : MapsTo g (Ioo 0 L) (closedBall p r) := fun x _ =>
    mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hnear x).trans (ha'.trans hρr))
  have h := hJ.comp_eVariationOn_le hg'
  have hsub : (fun x => log (pressure γ (f x))) =ᵐ[dx L] q ∘ g := by
    filter_upwards [he] with x hx
    exact congrArg q hx
  refine (iInf_le (fun g : {g : ℝ → ℝ // (fun x => log (pressure γ (f x))) =ᵐ[dx L] g} =>
    eVariationOn g.val (Ioo 0 L)) ⟨q ∘ g,hsub⟩).trans (h.trans ?_)
  refine (mul_le_mul_right hvar _).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul J.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg J.coe_nonneg ha]
end Glass.New12
