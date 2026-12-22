import Paper.Sections.TransportSumSlice
import Paper.Sections.RunSystem

/-! §9.3. Integrability of the actual transport vector from the measurable
trial labels. No integrability or smallness of the compatibility error is
used, and no joint continuity of U is needed. -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
local instance transportSumMeasure : MeasurableSpace GasMatrix := borel GasMatrix
local instance transportSumBorel : BorelSpace GasMatrix := ⟨rfl⟩

private theorem measurable_frozen_trial {γ : ℝ} (hg : 1 < γ)
    (Z R : ℝ × ℝ → GasMatrix) (v : ℝ × ℝ → ℝ)
    (hz : Measurable Z) (hr : Measurable R) (hv : Measurable v)
    (hZ : ∀ z, Z z 0 0 ≠ 0 ∧ Z z 2 2 ≠ 0) :
    Measurable (fun z => frozenTerm γ (Z z) (R z) (v z)) := by
  let D := {u : GasMatrix × GasMatrix × ℝ | u.1 0 0 ≠ 0 ∧ u.1 2 2 ≠ 0}
  have hc : ContinuousOn (fun u : GasMatrix × GasMatrix × ℝ =>
      frozenTerm γ u.1 u.2.1 u.2.2) D :=
    fun x hx => (frozenTerm_smooth hg (x:=x) hx.1 hx.2).continuousAt.continuousWithinAt
  let A : ℝ × ℝ → D := fun z => ⟨(Z z,R z,v z),hZ z⟩
  have ha : Measurable A := (hz.prodMk (hr.prodMk hv)).subtype_mk
  exact hc.domRestrict.measurable.comp ha

theorem transport_sum_integrable {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ Ioc (0:ℝ) δ, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {n : ℕ} {F : TrialRun ι κ ν α n H}, F.Valid γ (reference γ) c b →
      F.Observables γ → IntegrableOn
        (trialTransport γ F.U (bandsQ F.a F.d F.k) F.v F.R) (strip 1 H) := by
  let P := stateMatrix γ (reference γ)
  obtain ⟨r,hr,hf⟩ := frozenTerm_bound hg (P:=P) (Real.exp_pos _).ne' (Real.exp_pos _).ne'
  obtain ⟨δ,hδ,hz⟩ := trial_matrix_small hg hH (reference γ) hr
  obtain ⟨η,_,D,hη,_,hD,hu⟩ := refined hg (show reference γ 1 = 0 from rfl) hH
  obtain ⟨K,_,hk⟩ := label_bounds hg
  obtain ⟨C,hC,hbnd⟩ := hf (max K 2)
  refine ⟨min (η/11) (min (δ/11) (1/44)),by positivity,?_⟩
  intro b hb c hc ι κ ν α _ _ _ n F hv ho
  obtain ⟨hη',h'⟩ := le_min_iff.mp hb.2
  obtain ⟨hδ',hb'⟩ := le_min_iff.mp h'
  have h₀ := (hv.init.bounds ⟨hb.1.le,by linarith only [hb']⟩ hc.2).2
  norm_num at h₀
  have hV : 0 < 11*b := mul_pos (by norm_num) hb.1
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk
  obtain ⟨hmax,_,hstat⟩ := hu (11*b) ⟨hV.le,by linarith only [hη']⟩ hv.motion data hv.eq h₀
  have ht := left_mem_Icc.mpr hH
  have hi₀ : (∑ l, F.a.m l 0) ≤ 1 := by
    have he : F.a.total 0 = ∑ l, F.a.m l 0 := by simp [TrialBand.total,runningMass]
    unfold bandsMass at h₀
    linarith only [he,h₀,hb',F.d.nonneg_total ht,F.k.nonneg_total ht]
  have hs := hv.motion.finalSystem (V:=11*b) (J:=D) hg hH hmax
    ((hstat hv.init.1).trans (mul_le_of_le_one_right (by positivity) hi₀))
  have hsmall := hz (11*b) ⟨hV.le,by linarith only [hδ']⟩ hs
  have hR := hs.fields (by linarith only [hb']) (fun M h => (hk M h).1)
  let Z := uncurry (trialZ γ F.U)
  have hZ (z) : Z z 0 0 ≠ 0 ∧ Z z 2 2 ≠ 0 :=
    ⟨(Real.exp_pos _).ne',(Real.exp_pos _).ne'⟩
  have hm : MeasurableSet (strip 1 H) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : strip 1 H ⊆ Icc 0 H ×ˢ Icc (0:ℝ) 1 :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  unfold trialTransport transportFlux
  apply integrable_finsetSum
  intro e _
  have hq := bandsQ_continuousOn F.a F.d F.k e
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hq
  let G := fun z : ℝ × ℝ => frozenTerm γ (Z z) (F.R z.1 e) (F.v z.1 e)
  have hG : Measurable G := measurable_frozen_trial hg Z _ _ ho.matrix
    ((ho.field e).comp measurable_fst) ((ho.vel e).comp measurable_fst) hZ
  have hi : IntegrableOn G (strip 1 H) := by
    apply ((hv.motion.generator_integrable hg e (ho.field e).aestronglyMeasurable).integrable.norm.const_mul C).mono'
      hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hm] with z hz'
    have ht := (hsub hz').1
    exact hbnd (Z z) (F.R z.1 e) (F.v z.1 e) (hsmall _ ht _)
      ((hR _ ht e).trans (le_max_left _ _)) ((hv.motion.speed _ ht e).trans (le_max_right _ _))
  exact hi.integrable.bdd_smul B ((hq.mono hsub).aestronglyMeasurable hm)
    (ae_restrict_of_forall_mem hm fun z hz' => hB z (hsub hz'))

end Glass
