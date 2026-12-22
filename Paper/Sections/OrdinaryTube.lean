import Paper.Sections.OrdinaryMotionBound

/-! §9.3. Integrate the ordinary-d displacement against the actual wave
densities. The spatial integral extends to the whole line. -/
noncomputable section
open MeasureTheory Filter Set Real Function
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
local instance ordinaryTubeMeasure : MeasurableSpace GasMatrix := borel GasMatrix
local instance ordinaryTubeBorel : BorelSpace GasMatrix := ⟨rfl⟩

variable {γ H V B C K t : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {F : MeshRun (Fin L) κ ν N n H} {H₀ φ : ℝ → ℝ} {S O : Finset κ}
    {J : Finset (Fin L)} {y : ν → ℝ} {p : State}

private theorem ordinary_meas_aux (Z : ℝ → ℝ → GasMatrix) (Y : ℝ → ℝ)
    (hz : Measurable (uncurry Z)) (hy : Measurable Y) :
    Measurable (fun z : ℝ × ℝ => ‖Z z.1 z.2 - Z z.1 (Y z.1)‖) := by
  have h : Measurable (fun z : ℝ × ℝ => Z z.1 (Y z.1)) :=
    hz.comp (measurable_fst.prodMk (hy.comp measurable_fst))
  exact (hz.sub h).norm

omit [Fintype ν] in
theorem ordinaryDisplacement_measurable (ho : F.Observables γ) (S : Finset κ) :
    Measurable (uncurry (ordinaryDisplacement γ F S)) := by
  change Measurable (fun z : ℝ × ℝ => ordinaryDisplacement γ F S z.1 z.2)
  unfold ordinaryDisplacement
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact (F.d.labelDensity_measurable i (ho.xd i) (ho.md i)).mul
    (ordinary_meas_aux (trialZ γ F.U) (F.d.X i) ho.matrix (ho.xd i))

theorem ordinaryDisplacement_slice (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ht : t ∈ Icc 0 H) (hz : ∀ z, ‖trialZ γ F.U t z‖ ≤ B) (S : Finset κ)
    (U : Set ℝ) :
    Integrable (ordinaryDisplacement γ F S t) ∧
    (∑ i ∈ Sᶜ, ∫ x in U, F.d.labelDensity t x i *
      ‖trialZ γ F.U t x - trialZ γ F.U t (F.d.X i t)‖) ≤ ∫ x, ordinaryDisplacement γ F S t x := by
  have hc : Continuous (trialZ γ F.U t) := continuous_iff_continuousAt.mpr
    fun z => (hm.spatial t ht z).continuousAt
  have hi (i : κ) : Integrable (fun x => F.d.labelDensity t x i *
      ‖trialZ γ F.U t x - trialZ γ F.U t (F.d.X i t)‖) := by
    obtain ⟨hq,hp,hi⟩ := F.d.label_spec ht i
    refine (hi.mul_const (B+B)).mono'
      (hq.mul (hc.sub continuous_const).norm).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hp x) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hz x) (hz _))) (hp x)
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  unfold ordinaryDisplacement
  rw [integral_finsetSum _ fun i _ => hi i]
  apply Finset.sum_le_sum
  intro i _
  exact setIntegral_le_integral (hi i) (Eventually.of_forall
    (fun x => mul_nonneg (F.d.density_pos ht x i) (norm_nonneg _)))

theorem ordinary_tube_bound (hH : 0 ≤ H) (hg : MeshGaps F H₀ S)
    (hp : MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N))
    (hc : OrdinaryWindow F S C V) (ho : F.Observables γ)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (hs : TrialBand.BandBounds F.a F.d F.k V)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hz : ∀ t ∈ Icc 0 H, ∀ z, ‖trialZ γ F.U t z‖ ≤ B)
    (hr : ∀ t ∈ Icc 0 H, ∀ e, ‖F.R t e‖ ≤ K) :
    let w := meshWidth 0 N
    Integrable (uncurry (ordinaryDisplacement γ F S)) ((volume.restrict (Icc 0 H)).prod volume) ∧
    (∫ t in (0:ℝ)..H, ∫ x, ordinaryDisplacement γ F S t x) ≤
      B*K*(32*w*V^2 + 2*H*C*√w*V^3) := by
  intro w
  let μ := (volume.restrict (Icc (0:ℝ) H)).prod (volume : Measure ℝ)
  let Q := fun z : ℝ × ℝ => bandDensity F.d.X F.d.m F.d.φ z.1 z.2
  let A := fun z : ℝ × ℝ => Q z * tubeMass F.a w z.1 z.2
  let D := fun z : ℝ × ℝ => Q z * tubeMass F.k w z.1 z.2
  let T := C*√w*V^2
  have hT : 0 ≤ T := by unfold T; positivity
  have hq : Integrable Q μ := by
    simpa only [mul_one,Q,μ] using F.d.band_mul_integrable (Q := fun _ => 1) continuousOn_const
  have hq' : (∫ z, Q z ∂μ) ≤ H*(2*V) := by
    rw [integral_prod _ hq]
    refine (integral_mono_ae hq.integral_prod_left (integrable_const (2*V)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (F.d.density_total ht).2.trans hs.td
    · rw [setIntegral_const,Real.volume_real_Icc_of_le hH,smul_eq_mul,sub_zero]
  obtain ⟨ha,ha'⟩ := F.d.weighted_tube_interval F.a (by intro he; cases he) hH hp.small.1.le hs.td hs.ta
  obtain ⟨hd,hd'⟩ := F.d.weighted_tube_interval F.k (by intro he; cases he) hH hp.small.1.le hs.td hs.tk
  change Integrable A μ at ha
  change Integrable D μ at hd
  rw [intervalIntegral.integral_of_le hH,← integral_Icc_eq_integral_Ioc] at ha' hd'
  have hlu : (∫ z, A z ∂μ) ≤ 16*w*V^2 := by rw [integral_prod _ ha]; exact ha'
  have hru : (∫ z, D z ∂μ) ≤ 16*w*V^2 := by rw [integral_prod _ hd]; exact hd'
  let W := fun z => B*K*(A z + D z + Q z*T)
  have hi : Integrable W μ := ((ha.add hd).add (hq.mul_const T)).const_mul _
  have hle : ∀ᵐ z ∂μ, 0 ≤ uncurry (ordinaryDisplacement γ F S) z ∧
      uncurry (ordinaryDisplacement γ F S) z ≤ W z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := H)))] with z ht
    change z.1 ∈ Icc 0 H at ht
    exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (F.d.density_pos ht z.2 i) (norm_nonneg _),
      ordinary_motion_bound hg hp hc hm ht hB hK hC (hz _ ht) (hr _ ht) z.2⟩
  have hu := hi.mono' (ordinaryDisplacement_measurable ho S).aestronglyMeasurable
    (hle.mono fun z h => (Real.norm_of_nonneg h.1).trans_le h.2)
  refine ⟨hu,?_⟩
  rw [intervalIntegral.integral_of_le hH,← integral_Icc_eq_integral_Ioc]
  have hu' := integral_mono_ae hu hi (hle.mono fun _ h => h.2)
  rw [integral_prod _ hu] at hu'
  apply hu'.trans
  unfold W
  rw [integral_const_mul,integral_add (f := fun z => A z + D z) (ha.add hd) (hq.mul_const T),
    integral_add ha hd,integral_mul_const]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hlu hru) (mul_le_mul_of_nonneg_right hq' hT))
    (mul_nonneg hB hK)).trans_eq (by unfold T; ring)


/-- Uniform constants for the full run. V is the initial variation budget,
not its coarser upper bound 11 b. The estimate also holds when V = 0. -/
theorem ordinary_tube (hg : 1 < γ) (hH : 0 ≤ H) (hC : 0 ≤ C) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {H₀ φ : ℝ → ℝ} {S O : Finset κ}
      {J : Finset (Fin L)} {y : ν → ℝ},
      F.Valid γ (reference γ) c b →
      (∀ t ∈ Icc 0 H, (∀ l, 0 ≤ F.v t (la l)) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N) → MeshGaps F H₀ S →
      F.Observables γ → OrdinaryWindow F S C (bandsMass F.a F.d F.k 0) →
      let w := meshWidth 0 N
      let V := bandsMass F.a F.d F.k 0
      Integrable (uncurry (ordinaryDisplacement γ F S)) ((volume.restrict (Icc 0 H)).prod volume) ∧
      (∫ t in (0:ℝ)..H, ∫ x, ordinaryDisplacement γ F S t x) ≤
        K*(w*V^2 + √w*V^3) := by
  obtain ⟨η,_,hη,_,hr⟩ := run_system hg hH
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) one_pos
  obtain ⟨K,hK,hk⟩ := label_bounds hg
  obtain ⟨α,_,hα,_,hu⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  let P := stateMatrix γ (reference γ)
  let B := 1+‖P‖
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min η (min (δ/11) (min (α/11) (1/44))),B*K*(32+2*H*C),by positivity,
    by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n F H₀ φ S O J y hv hvel hp hgap ho hw w V
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb.2
  obtain ⟨hb₃,hb₄⟩ := le_min_iff.mp hb₂
  obtain ⟨hb₅,hb₆⟩ := le_min_iff.mp hb₄
  have h₀ := (hv.init.bounds ⟨hb.1.le,by linarith only [hb₆]⟩ hc.2).2
  norm_num at h₀
  have ht := left_mem_Icc.mpr hH
  have hV : V ∈ Icc (0:ℝ) α := ⟨add_nonneg
    (add_nonneg (F.a.nonneg_total ht) (F.d.nonneg_total ht)) (F.k.nonneg_total ht),
    h₀.trans (by linarith only [hb₅])⟩
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have hbands := (hu _ hV hv.motion hd hv.eq le_rfl).2.1.bands
  have hs := (hr b ⟨hb.1,hb₁⟩ c hc hv hvel).1
  have hsmall := hz (11*b) ⟨mul_nonneg (by norm_num) hb.1.le,by linarith only [hb₃]⟩ hs
  have hbound (t) (ht : t ∈ Icc 0 H) (x) : ‖trialZ γ F.U t x‖ ≤ B :=
    (norm_le_norm_sub_add (trialZ γ F.U t x) P).trans (add_le_add_left (hsmall t ht x) _)
  obtain ⟨hi,hb'⟩ := ordinary_tube_bound hH hgap hp hw ho hv.motion hbands hB.le hK.le hC hbound
    (hs.fields (by linarith only [hb₆]) (fun M h => (hk M h).1))
  refine ⟨hi,hb'.trans ?_⟩
  rw [mul_assoc (B*K)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB.le hK.le)
  have hw' : 0 < w := hp.small.1
  have hv' := hV.1
  calc
    _ = 32*(w*V^2) + 2*H*C*(√w*V^3) := by ring
    _ ≤ (32+2*H*C)*(w*V^2) + (32+2*H*C)*(√w*V^3) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by positivity)) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
        (by positivity))
    _ = _ := by ring

end Glass
