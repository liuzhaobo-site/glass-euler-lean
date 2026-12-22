import GraphConclude12
import PressureBV12
import Next.PairDilation
import Paper.Sections.Moment

/-! Original observation coordinates and the essential norms of (4.7). -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.Evolution12.Run.Graph
open New12

variable {γ L M : ℝ} {K : Set (ℝ × ℝ × ℝ)} {f g : Profile}

theorem Amount.essential {a : ℝ → Pair} (ha : Amount L a M) (hg : Integrable g (dx L))
    (he : (fun x => p2 γ (g x) - p2 γ (reference γ)) =ᵐ[dx L] a) :
    let u := fun x => p2 γ (g x) - p2 γ (reference γ)
    eLpNorm u ∞ (dx L) + tv2 L u ≤ ENNReal.ofReal M := by
  intro u
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hp : Measurable (pressure γ) :=
    (measurable_const.div (hc 0)).mul ((hc 2).sub (((hc 1).pow_const 2).div_const 2))
  have hm : Measurable (p2 γ) :=
    acousticPair.continuous.measurable.comp (hp.log.prodMk (hc 1))
  have hu : AEStronglyMeasurable u (dx L) :=
    (hm.comp_aemeasurable hg.aemeasurable).aestronglyMeasurable.sub aestronglyMeasurable_const
  refine le_trans (add_le_add ?_ ?_) ha
  · rw [eLpNorm_exponent_top hu]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [he,show ∀ᵐ x ∂dx L, x ∈ Ioo 0 L from ae_restrict_mem measurableSet_Ioo] with x hx h
    change ‖p2 γ (g x) - p2 γ (reference γ)‖ₑ ≤ _
    rw [hx,← ofReal_norm]
    exact le_iSup₂_of_le x (Ioo_subset_Icc_self h) le_rfl
  · exact (iInf_le (fun r : {r : ℝ → Pair // u =ᵐ[dx L] r} =>
      eVariationOn r.val (Ioo 0 L)) ⟨a,he⟩).trans (eVariationOn.mono _ Ioo_subset_Icc_self)

theorem gain_essential {d : ℝ → ℝ} (hL : 0 < L)
    (hf : Integrable f (dx L)) (hg : Integrable g (dx L))
    (hd : (fun z => entropy γ (g (L*z)) - entropy γ (f (L*z))) =ᵐ[dx 1] d)
    (hb : (⨆ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |d x|) + eVariationOn d (Ioo 0 1) ≤
      ENNReal.ofReal M) :
    let u := fun x => entropy γ (g x) - entropy γ (f x)
    eLpNorm u ∞ (dx L) + scalarTV L u ≤ ENNReal.ofReal M := by
  intro u
  have hu : AEStronglyMeasurable u (dx L) :=
    ((entropy_measurable γ).comp_aemeasurable hg.aemeasurable).aestronglyMeasurable.sub
      ((entropy_measurable γ).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  obtain ⟨he,hb'⟩ := scalar_dilation hL hd hb
  have he' : u =ᵐ[dx L] (fun x => d (x/L)) := by
    simpa only [u,mul_div_cancel₀ _ hL.ne'] using he
  refine le_trans (add_le_add ?_ ?_) hb'
  · rw [eLpNorm_exponent_top hu]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [he',show ∀ᵐ x ∂dx L, x ∈ Ioo 0 L from ae_restrict_mem measurableSet_Ioo] with x hx h
    rw [hx,← ofReal_norm,Real.norm_eq_abs]
    exact le_iSup₂_of_le x h le_rfl
  · exact iInf_le (fun r : {r : ℝ → ℝ // u =ᵐ[dx L] r} =>
      eVariationOn r.val (Ioo 0 L)) ⟨_,he'⟩

theorem estimate_47 (hg : 1 < γ) (hK : IsCompact K) :
    ∃ R D : ℝ, 0 < R ∧ 0 < D ∧ ∀ {L H κ A V J : ℝ} {Γ : ℝ → ℝ} {U : ℕ → Path}
      {f : Profile} {B : ℕ → ℝ},
      0 < L → L ≤ 4 → 0 ≤ H → H ≤ R → 0 < κ → 0 ≤ A → A ≤ 1/2 → 0 ≤ V → V ≤ 1 →
      WaveConstant γ J K →
      Continuous Γ → (∀ x, Γ x ∈ Icc 0 8) →
      (∀ n, Prepared γ L H J A V (B n) K Γ κ (U n)) →
      Integrable f (dx L) → Tendsto (fun n => l1 L (U n 0) f) atTop (𝓝 0) →
      (∀ n, 0 ≤ B n) → Tendsto B atTop (𝓝 0) →
      Tendsto (fun n : ℕ × ℕ => ∫ t in Ioo (0:ℝ) 8, l1 L (U n.1 t) (U n.2 t))
        atTop (𝓝 0) →
      ∃ g : Profile, Integrable g (dx L) ∧
        Tendsto (fun n => l1 L (graphTrace Γ (U n)) g) atTop (𝓝 0) ∧
        let u := fun x => p2 γ (g x) - p2 γ (reference γ)
        let d := fun x => entropy γ (g x) - entropy γ (f x)
        eLpNorm d ∞ (dx L) + scalarTV L d ≤ ENNReal.ofReal (16*shockCoeff γ*A^3) ∧
        eLpNorm u ∞ (dx L) + tv2 L u ≤ ENNReal.ofReal (D*A) ∧
        ((∀ x, 6 ≤ Γ x) → eLpNorm u ∞ (dx L) + tv2 L u ≤ ENNReal.ofReal (D*A*V)) := by
  obtain ⟨R,D,hR,hD,est⟩ := graph_estimates hg hK
  refine ⟨R,D,hR,hD,?_⟩
  intro L H κ A V J Γ U f B hL hX hH hR' hk hA hA' hV hv hJ hm hi hs hf ht hB hB' hc
  obtain ⟨g,hg',ht',⟨a,ha,ha',ha''⟩,d,hd,hb⟩ :=
    est hL hX hH hR' hk hA hA' hV hv hJ hm hi hs hf ht hB hB' hc
  exact ⟨g,hg',ht',gain_essential hL hf hg' hd hb,ha'.essential hg' ha,
    fun hl => (ha'' hl).essential hg' ha⟩

end Glass.Evolution12.Run.Graph

