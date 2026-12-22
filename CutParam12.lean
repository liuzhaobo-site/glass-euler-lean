import ColumnParam12

/-! Cut corrections as functions of the trial parameters. At zero
group mass it is the *density times the correction* which is used. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H} {Z : X → ℝ → GasMatrix}


theorem weighted_zero_ratio {m D : X → ℝ} {F : X → GasMatrix}
    (hm : Continuous m) (hd : Continuous D) (hf : Continuous F)
    (hn : ∀ u, 0 ≤ m u) (hl : ∀ u, m u ≤ D u)
    (hz : ∀ u, D u = 0 → F u = 0) :
    Continuous (fun u => m u • ((D u)⁻¹ • F u)) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases he : D u = 0
  · rw [ContinuousAt,he,inv_zero,zero_smul,smul_zero]
    apply squeeze_zero_norm (a := fun v => ‖F v‖)
    · intro v
      rw [smul_smul,← div_eq_mul_inv,norm_smul,Real.norm_eq_abs,abs_of_nonneg
        (div_nonneg (hn v) ((hn v).trans (hl v)))]
      exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (hl v) ((hn v).trans (hl v)))
    · simpa only [hz u he,norm_zero] using hf.norm.tendsto u
  exact hm.continuousAt.smul ((hd.continuousAt.inv₀ he).smul hf.continuousAt)

theorem weight_deriv_cont (hc : IsCutProfile H₀)
    {Y : X → Fin L → ℝ} (hy : Continuous Y) (w s : ℝ) (i j : Fin L) :
    Continuous (fun v => deriv (fun t => groupWeight H₀ w (Y v) t i j) s) := by
  by_cases he : i = j
  · simp only [groupWeight,cutArray,ite_eq_left he]
    exact continuous_const
  simp only [groupWeight,cutArray,ite_eq_right he]
  change Continuous (fun v => deriv (cutWeight H₀ w (orderedGap (Y v) i j)) s)
  simp_rw [cutWeight_deriv hc]
  exact (((hc.smooth.continuous_deriv (by simp)).comp
    (((continuous_const.sub ((orderedGap_continuous i j).comp hy)).div_const _).sub
      continuous_const)).neg).div_const _

theorem cut_deriv_cont (hg : 1 < γ) (hc : IsCutProfile H₀)
    {Y m : X → Fin L → ℝ} (hy : Continuous Y) (hm : ∀ i, Continuous (fun v => m v i))
    (w s : ℝ) (i : Fin L) :
    Continuous (fun v => deriv (fun t => shockField γ (-1)
      (blendMass (groupWeight H₀ w (Y v) t) (m v) i)) s) := by
  simp_rw [fun v => cut_speed_deriv hg (p := groupWeight H₀ w (Y v)) (m v) i s
    (fun j => (groupWeight_smooth hc w (Y v) i j).differentiable (by simp) _)]
  have hb : Continuous (fun v => blendMass (groupWeight H₀ w (Y v) s) (m v) i) :=
    continuous_finsetSum _ fun j _ =>
      ((groupWeight_continuous hc w i j).comp (hy.prodMk continuous_const)).mul (hm j)
  exact (continuous_finsetSum _ fun j _ => (weight_deriv_cont hc hy w s i j).mul
    (hm j)).smul (((shockField_smooth hg (-1)).continuous_deriv (by simp)).comp hb)

/-- No clamping here. We need an event set on the entire time line
because the coefficients of TrialData are defined on the whole plane. -/
theorem stable_profile_ae (hc : IsCutProfile H₀) (hw : 0 < w)
    {Y : X → Fin L → ℝ} (hy : Continuous Y) (v : X) :
    ∀ᵐ z ∂plane, ∀ᶠ u in 𝓝 v, ∀ i j, (0 < groupWeight H₀ w (Y u) z.1 i j ↔
      0 < groupWeight H₀ w (Y v) z.1 i j) := by
  have he (i j : Fin L) : ∀ᵐ z ∂plane, z.1 ≠ (1-orderedGap (Y v) i j / w^4)/√w :=
    Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne _)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))] with z hz
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hj : i = j
  · simp [hj,groupWeight,cutArray]
  simp only [groupWeight,cutArray,ite_eq_right hj,cutWeight_pos hc hw]
  have hn : orderedGap (Y v) i j ≠ w^4 * (1-z.1*√w) := by
    intro h
    apply hz i j
    rw [eq_div_iff (sqrt_pos.mpr hw).ne',h,mul_div_cancel_left₀ _ (pow_pos hw 4).ne']
    ring
  have ht := ((orderedGap_continuous i j).comp hy).tendsto v
  rcases hn.lt_or_gt with h|h
  · filter_upwards [ht.eventually (gt_mem_nhds h)] with u hu
    exact iff_of_true hu h
  · filter_upwards [ht.eventually (lt_mem_nhds h)] with u hu
    exact iff_of_false (not_lt.mpr (le_of_lt hu)) (not_lt.mpr h.le)

theorem fixed_sum_ratio {ι : Type} [Fintype ι] (l : ι)
    {m : X → ι → ℝ} {F : X → ι → GasMatrix}
    (hm : ∀ i, Continuous (fun v => m v i)) (hf : ∀ i, Continuous (fun v => F v i))
    (hn : ∀ u i, 0 ≤ m u i) (hz : ∀ u i, m u i = 0 → F u i = 0) :
    Continuous (fun u => m u l • ((∑ i, m u i)⁻¹ • ∑ i, F u i)) := by
  apply weighted_zero_ratio (hm l) (continuous_finsetSum _ fun i _ => hm i)
    (continuous_finsetSum _ fun i _ => hf i) (fun u => hn u l)
    (fun u => Finset.single_le_sum (f := m u) (fun i _ => hn u i) (Finset.mem_univ l))
  intro u hu
  exact Finset.sum_eq_zero fun i hi =>
    hz u i (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn u j) |>.mp hu i hi)

variable {A₀ : X → TrialBand (Fin L) .a H}

theorem param_integrated_cut [CompactSpace X] (p : ParamBand A₀)
    (hz : Continuous (Function.uncurry Z)) (hu : ∀ v x, IsUnit (Z v x))
    {D : X → GasMatrix} (hd : Continuous D) (i : Fin L) (s : ℝ) :
    Continuous (fun v => ∫ x, (A₀ v).labelDensity s x i • (Z v x * D v * (Z v x)⁻¹)) := by
  obtain ⟨K,hK,hout⟩ := p.support i s
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support hK
  · have hq : Continuous (fun z : X × ℝ => (A₀ z.1).labelDensity s z.2 i) :=
      ((p.masses i s).comp continuous_fst).mul (p.shift i s)
    exact (hq.smul ((hz.mul (hd.comp continuous_fst)).mul
      (paramInverse hz hu))).continuousOn
  intro v x _ hx
  simp [TrialBand.labelDensity,hout v x hx]

private theorem group_sum_eq {E : Type} [AddCommMonoid E] {Y Y' : Fin L → ℝ}
    (l : Fin L) (f : Fin L → E)
    (he : ∀ i j, 0 < groupWeight H₀ w Y s i j ↔ 0 < groupWeight H₀ w Y' s i j) :
    (∑ i : groupClass H₀ w Y s l, f i.val) =
      ∑ i : groupClass H₀ w Y' s l, f i.val := by
  have h (y : Fin L → ℝ) : (∑ i : groupClass H₀ w y s l, f i.val) =
      ∑ i, if 0 < groupWeight H₀ w y s l i then f i else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun i => by simp) f).symm
  rw [h,h]
  simp_rw [he]

theorem correction_at [CompactSpace X] (hg : 1 < γ) (hc : IsCutProfile H₀)
    (p : ParamBand A₀) (hn : ∀ u i, 0 ≤ (A₀ u).m i s)
    {U : X → Path} (hz : Continuous (fun z : X × ℝ => stateMatrix γ (U z.1 s z.2)))
    {v : X} (he : ∀ᶠ u in 𝓝 v, ∀ i j, 0 < groupWeight H₀ w (fun k => (A₀ u).X k 0) s i j ↔
      0 < groupWeight H₀ w (fun k => (A₀ v).X k 0) s i j)
    (l : Fin L) (x : ℝ) :
    ContinuousAt (fun u => (A₀ u).labelDensity s x l •
      groupCorrection γ (A₀ u) (U u) H₀ w s l) v := by
  let Y := fun u k => (A₀ u).X k 0
  let m := fun u k => (A₀ u).m k s
  let Z := fun u y => stateMatrix γ (U u s y)
  let D := fun u i => deriv (fun t => shockField γ (-1)
    (blendMass (groupWeight H₀ w (Y u) t) (m u) i)) s
  let F := fun u i => ∫ y, (A₀ u).labelDensity s y i • (Z u y * D u i * (Z u y)⁻¹)
  have hy : Continuous Y := continuous_pi fun i => p.paths i 0
  have hm (i) : Continuous (fun u => m u i) := p.masses i s
  have hd (i) : Continuous (fun u => D u i) := cut_deriv_cont hg hc hy (m := m) hm w s i
  have hf (i) : Continuous (fun u => F u i) :=
    param_integrated_cut p (Z := Z) hz (fun _ _ => gasMatrix_isUnit _ _ _ _) (hd i) i s
  have hzero (u i) : m u i = 0 → F u i = 0 := by
    intro h
    change (A₀ u).m i s = 0 at h
    simp [F,TrialBand.labelDensity,h]
  let I := groupClass H₀ w (Y v) s l
  let a : I := ⟨l,by simp [groupWeight,cutArray]⟩
  have hw := fixed_sum_ratio a (m := fun u i => m u i.val) (F := fun u i => F u i.val)
    (fun i => hm i.val) (fun i => hf i.val) (fun u i => hn u i.val) (fun u i => hzero u i.val)
  have hsh : Continuous (fun u => (A₀ u).φ l (x - (A₀ u).X l s)) :=
    (p.shift l s).comp' (f := fun u => (u,x)) (by fun_prop)
  apply (hsh.smul hw).continuousAt.congr
  filter_upwards [he] with u hu
  symm
  change (A₀ u).labelDensity s x l •
    ((∑ i : groupClass H₀ w (Y u) s l, m u i.val)⁻¹ •
      ∑ i : groupClass H₀ w (Y u) s l, F u i.val) = _
  rw [group_sum_eq l (m u) hu,group_sum_eq l (F u) hu]
  rw [TrialBand.labelDensity,mul_comm,mul_smul]
  rfl

namespace Profiles
variable [CompactSpace X] (p : Profiles γ G)
include p
omit [Fintype κ] [Fintype ν] in
theorem correction (hg : 1 < γ) (hc : IsCutProfile H₀) (hw : 0 < meshWidth 0 N)
    (hn : ∀ u s i, 0 ≤ (G u).a.m i s)
    (v : X) (j : Fin (10*N)) (l : Fin L) :
    ∀ᵐ z ∂plane, ContinuousAt
      (fun u => cellCorrection γ (G u).a (G u).U H₀ N j l z.1 z.2) v := by
  filter_upwards [stable_profile_ae hc hw p.centers v] with z he
  by_cases h : z.2 ∈ meshCell 0 N j.val
  · simp only [cellCorrection,Set.indicator_of_mem h]
    exact correction_at hg hc p.plus (fun u i => hn u z.1 i)
      (U := fun u => (G u).U) (p.sliceState z.1) he l z.2
  simp only [cellCorrection,Set.indicator_of_notMem h]
  exact continuousAt_const

end Profiles

/-- An extension outside the physical slab may be chosen consistently by
clamping time in the paths and masses, then using the same generator formulas.
Only the speeds may jump and must be treated separately. -/
structure RawTrial (γ H V h δ : ℝ) (G : X → MeshRun (Fin L) κ ν N n H)
    (H₀ : ℝ → ℝ) (S : Finset κ) : Prop extends Profiles γ G where
  valid : ∀ v s, s ∈ Ico (0:ℝ) H → Slice γ V h δ (G v) s
  nonneg : ∀ u s i, 0 ≤ (G u).a.m i s
  formula : ∀ v t e, (G v).R t e = rawR γ G H₀ S e (v,t)
  speeds : ∀ v e, Measurable (fun t => (G v).v t e)
  stable : ∀ v e, ∀ᵐ z ∂plane, ContinuousAt (fun u => (G u).v z.1 e) v

namespace RawTrial
variable (g : RawTrial γ H V h δ G H₀ S)
include g

theorem observable (hg : 1 < γ) (hc : IsCutProfile H₀) (v : X) :
    (G v).Observables γ := by
  refine ⟨?_,fun l => ?_,fun l => ?_,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,
    g.speeds v,fun e => ?_⟩
  · exact (g.state.comp' (f := fun z => (v,z)) (by fun_prop)).measurable
  · exact ((g.plus.path l).comp' (f := fun t => (v,t)) (by fun_prop)).measurable
  · exact ((g.plus.mass l).comp' (f := fun t => (v,t)) (by fun_prop)).measurable
  · exact ((g.minus.path i).comp' (f := fun t => (v,t)) (by fun_prop)).measurable
  · exact ((g.minus.mass i).comp' (f := fun t => (v,t)) (by fun_prop)).measurable
  · exact ((g.fixed.path i).comp' (f := fun t => (v,t)) (by fun_prop)).measurable
  · exact ((g.fixed.mass i).comp' (f := fun t => (v,t)) (by fun_prop)).measurable
  simp_rw [g.formula]
  exact ((g.generators hg hc S e).comp' (f := fun t => (v,t)) (by fun_prop)).measurable

theorem trial [CompactSpace X] (hg : 1 < γ) (hc : IsCutProfile H₀) (hw : 0 < meshWidth 0 N) :
    TrialData γ H V h δ G H₀ S := by
  refine ⟨g.observable hg hc,g.valid,continuous_pi fun i => continuous_pi fun t =>
    g.minus.paths i t,fun e => (g.densities e).continuousOn,?_,g.stable,?_,
    fun v e => ae_of_all _ fun z => (g.columns hg hc S z.1 e).continuousAt,
    g.correction hg hc hw g.nonneg⟩
  · exact fun v => ae_of_all _ fun z =>
      (g.state.comp' (f := fun u => (u,z)) (by fun_prop)).continuousAt
  intro v e
  apply ae_of_all
  intro z
  simp_rw [g.formula]
  exact ((g.generators hg hc S e).comp' (f := fun u => (u,z.1)) (by fun_prop)).continuousAt
end RawTrial

end RateMap
end Glass.Reverse12.Weighted

