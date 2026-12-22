import DirGain12

open Set Metric MeasureTheory Filter Real Glass.New12
open scoped ENNReal Topology
noncomputable section
namespace Glass.EntropyLocal12
variable {γ L T ρ : ℝ} {U : Path} {p : State} {ν : Measure Plane}

private theorem compact_pressure (hg : 1 < γ) (hρ : 0 < ρ)
    (hball : closedBall p ρ ⊆ {u | Physical γ u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, ∀ f : Profile, Near L p ρ f →
      scalarTV L (fun x => log (pressure γ (f x))) ≤ ENNReal.ofReal (C*ρ) := by
  let q : State → ℝ := fun u => log (pressure γ u)
  have hq : ContDiffOn ℝ 1 q {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).of_le (by decide)
  obtain ⟨J,hJ⟩ := ((hq.locallyLipschitzOn (physical_convex hg)).mono hball).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall p ρ)
  refine ⟨2*((J:ℝ)+1),by positivity,?_⟩
  intro L f hf
  obtain ⟨g,he,a,ha,ha',hnear,hvar⟩ := near_rep hρ hρ hf
  have hg' : MapsTo g (Ioo 0 L) (closedBall p ρ) := fun x _ =>
    mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hnear x).trans ha')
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

private theorem rect_growth {D a S : ℝ}
    (hv : VariationMeasure L T (logP γ U) (0,1) ν)
    (hu : Admissible γ L T U) (hb : Budget L T p ρ U)
    (ha : 0 ≤ a) (ht : a+S ≤ T) (hL : 0 < L) (hS : 0 < S)
    (hρ : 0 < ρ) (hD : 0 < D)
    (h : ∀ L : ℝ, ∀ f : Profile, Near L p ρ f →
      scalarTV L (fun x => log (pressure γ (f x))) ≤ ENNReal.ofReal (D*ρ)) :
    ν (cropRect a 0 S L) ≤ ENNReal.ofReal (D*ρ*S) := by
  have hx : 0+L ≤ L := by simp
  rw [hv.2.2 (cropRect a 0 S L) (isOpen_Ioo.prod isOpen_Ioo)]
  apply iSup_le
  rintro ⟨φ,hφ,hs,h₁⟩
  have hp : IsTest L S (fun z => φ ((a,0)+z)) := by
    refine ⟨hφ.1.comp (contDiff_const.add contDiff_id),
      hφ.2.1.comp_homeomorph (Homeomorph.addLeft (a,(0:ℝ))),?_⟩
    intro z hz
    have h := hs (tsupport_comp_subset_preimage
      (f := fun z : Plane => (a,0)+z) φ (continuous_const.add continuous_id) hz)
    change (a+z.1 ∈ Ioo a (a+S) ∧ 0+z.2 ∈ Ioo 0 (0+L)) at h
    simpa only [strip,mem_prod,mem_Ioo,lt_add_iff_pos_right,add_lt_add_iff_left,zero_add] using h
  apply ENNReal.ofReal_le_ofReal
  change derivTest L T (logP γ U) (0,1) φ ≤ _
  rw [derivTest,derivTest_rect ha le_rfl ht hx hs,← crop_rect_integral]
  have hu' := crop_admissible ha le_rfl ht hx hu
  have hb' := crop_budget ha le_rfl ht hx hb
  let E := fun u => log (pressure γ u)
  have hc (i : Fin 3) : Measurable (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous.measurable
  have hm : Measurable E := ((measurable_const.div (hc 0)).mul
    ((hc 2).sub (((hc 1).pow_const 2).div_const 2))).log
  have he : ContinuousOn E {u | Physical γ u} :=
    ((pressure_smooth γ).log (fun _ h => h.2.ne')).continuousOn
  suffices hs' : -(∫ z in strip L S, E (crop U a 0 z.1 z.2) *
      fderiv ℝ (fun y : Plane => φ ((a,0)+y)) z (0,1)) ≤ D*ρ*S by
    simp only [fderiv_comp_add_left] at hs'
    exact hs'
  refine (neg_le_abs _).trans (spatial_deriv_bound hu' hb'.1 hL hS hp (fun _ => h₁ _) hm he ?_)
  intro t ht d hd hl
  rw [mul_comm,← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ d*(D*ρ)),
    ENNReal.ofReal_mul hd.le]
  exact (scalar_translation hd hl (fun x => E (crop U a 0 t x))).trans
    (mul_le_mul_right (h L _ (hb'.2 t ht)) _)

/-- Uniform linear growth on compactly contained balls, obtained from
the variation of horizontal sections in the time interval of length 4r. -/
theorem pressure_growth (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : Budget L T p ρ U) (ha : Admissible γ L T U)
    (hν : VariationMeasure L T (logP γ U) (0,1) ν) :
    ∀ z ∈ strip L T, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ν.real (closedBall z r) ≤ C*r := by
  obtain ⟨D,hD,h⟩ := compact_pressure hg hr hk
  rintro z ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩
  refine ⟨4*D*ρ,by positivity,?_⟩
  have H : 0 < min (min z.1 (T-z.1)) (min z.2 (L-z.2))/2 :=
    half_pos (lt_min (lt_min h₀ (sub_pos.mpr h₁)) (lt_min h₂ (sub_pos.mpr h₃)))
  filter_upwards [Ioo_mem_nhdsGT H,Ioo_mem_nhdsGT hT] with r hr' _
  obtain ⟨hr₀,hr₁⟩ := hr'
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2),lt_min_iff,lt_min_iff,lt_min_iff] at hr₁
  have hs : closedBall z r ⊆ cropRect (z.1-2*r) 0 (4*r) L := by
    intro x hx
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at hx
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hm := (measure_mono hs).trans (rect_growth hν ha hb (by linarith) (by linarith)
    hL (by positivity) hr hD h)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
    ((ENNReal.toReal_ofReal (by positivity)).trans (by ring))

end Glass.EntropyLocal12
