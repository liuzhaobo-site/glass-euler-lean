import Sharp12
import Paper.Sections.GeneratorLocal
import Paper.Sections.BalanceSmooth
import Paper.Sections.TimeReconstruction
import Mass12
import Paper.Sections.SourceBudget
import Paper.Sections.RunIncrement
import Paper.Sections.AnchorIntegral
import Paper.Sections.CompatIntegrable

/-! The physical-strip estimate (9.8), with the non-dyadic schedule.
The old MeshRun record is just a container. Neither TrialRun.Valid
nor MeshSchedule is an input: both would impose dyadic initial data.
N counts principals and k is the independent mesh parameter. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
    {H γ b σ C K L a V : ℝ} {H₀ φ : ℝ → ℝ}
    {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
    {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
    {S : Finset κ}

/-- The same local density, bracket and cut as in the rate equations. -/
structure ProjectionData (γ : ℝ) (F : MeshRun (Fin d) κ ν k n H)
    (H₀ : ℝ → ℝ) (r : Fin (10*k) ≃ ν) (N : ℕ) (z : ℕ → ℝ)
    (P : ℝ → ℕ → ℝ) (W : Fin (10*k) → ℝ) (b σ C K L a : ℝ) : Prop where
  count : 0 < N
  schedule : Schedule z
  nonneg : ∀ u, 0 ≤ W u
  budget : Bounds b σ (∑ u, W u) C K L a (meshWidth 0 k)
  localData : ∀ u : Fin (10*k), ∀ x ∈ meshCell 0 k u.val, ∀ t ∈ Ioo 0 H, ∀ l,
    CellPoint count z (P t) b σ (∑ v, W v) C K L a (meshCenter k u) (W u)
      (meshWidth 0 k) (F.a.labelDensity t x l) (F.k.labelDensity t x (r u))
      (groupCorrection γ F.a F.U H₀ (meshWidth 0 k) t l)
      (runMixB γ F t x (la l) (lk (r u)))

variable (e : ProjectionData γ F H₀ r N z P W b σ C K L a)

include e in
theorem ProjectionData.actual (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hk : 0 < k) (hh : 0 ≤ H) (hv : 0 ≤ V) (htot : F.a.total H ≤ 2*V)
    (ho : F.Observables γ) :
    ProjectionIntegral γ F H₀ r ∧
    meshLoss γ F H₀ r ≤ (K*100^16*4*C*(σ*b^3)^2)*V*((N:ℝ)⁻¹)^16 := by
  let w := meshWidth 0 k
  let D := K*(100/(N:ℝ))^16
  let Q := bandDensity F.a.X F.a.m F.a.φ
  let R := paidRadius γ F r
  let U := cellCorrection γ F.a F.U H₀ k
  let f (u : Fin (10*k)) (t x : ℝ) := projectionTotal (R u) (U u) t x
  have hw := e.budget.width
  have hD : 0 ≤ D := mul_nonneg e.budget.cutCoeff (by positivity)
  have hR (u l t x) : 0 ≤ R u l t x := div_nonneg (norm_nonneg _) (by norm_num)
  obtain ⟨hr,hu⟩ := ho.projection hg hc r
  have hm (u) : Measurable (Function.uncurry (f u)) := by
    simp only [f,projectionTotal,projectionLoss_eq (hR _ _ _ _)]
    exact Finset.measurable_fun_sum _ fun l _ => ((hu u l).sub (hr u l)).max measurable_const
  have hpoint (u : Fin (10*k)) (x) (hx : x ∈ meshCell 0 k u.val)
      (t) (ht : t ∈ Ioo 0 H) : f u t x ≤ D * Q t x * W u / w := by
    apply projectionTotal_density (q := F.a.labelDensity t x) (fun i => hR u i t x)
      hw hD (e.nonneg u) (F.a.density_pos (Ioo_subset_Icc_self ht) x) le_rfl
    intro l
    obtain ⟨hl,hs⟩ := (e.localData u x hx t ht l).dichotomy e.schedule e.budget (e.nonneg u)
    simp only [U,cellCorrection,indicator_of_mem hx]
    exact (lt_or_ge (100/(N:ℝ)) (theta e.count z (P t) (meshCenter k u))).imp hl hs
  have hi (u) : Integrable (Function.uncurry (f u)) ((dx H).prod volume) := by
    have hmu : ((dx H).prod (volume : Measure ℝ)) ≤
        (volume.restrict (Icc 0 H)).prod volume :=
      Measure.prod_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) le_rfl
    have hb := (F.a.band_mul_integrable (Q := fun _ => D*W u/w) continuousOn_const).mono_measure hmu
    apply hb.mono' (hm u).aestronglyMeasurable
    have htime : ∀ᵐ v ∂(dx H).prod (volume : Measure ℝ), v.1 ∈ Ioo 0 H :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [htime] with v ht
    change ‖f u v.1 v.2‖ ≤ Q v.1 v.2 * (D*W u/w)
    rw [Real.norm_of_nonneg (show 0 ≤ f u v.1 v.2 from
      Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    by_cases hx : v.2 ∈ meshCell 0 k u.val
    · exact (hpoint u _ hx _ ht).trans_eq (by ring)
    rw [show f u v.1 v.2 = 0 from projectionTotal_off_cell
      (γ := γ) (F := F) (r := r) (H₀ := H₀) (u := u) (t := v.1) hx]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => F.a.density_pos (Ioo_subset_Icc_self ht) _ i)
      (div_nonneg (mul_nonneg hD (e.nonneg _)) hw.le)
  have hfin : IsFiniteMeasure (dx H) := by unfold dx; infer_instance
  refine ⟨⟨integrable_finsetSum _ (fun u _ => hi u),?_⟩,?_⟩
  · unfold meshLoss meshProjection
    refine (integral_finsetSum Finset.univ (fun u _ => hi u)).trans ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_prod _ (hi u)]
    exact integral_congr_ae (Eventually.of_forall fun t =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => projectionTotal_off_cell
        (γ := γ) (F := F) (r := r) (H₀ := H₀) (u := u) (t := t) hx)).symm)
  · have hb := projection_cost (R := R) (D := U) (I := fun u => meshCell 0 k u.val)
      (Q := Q) (C' := 4) (fun _ => measurableSet_Icc) (fun _ => meshCell_volume hk _)
      hw hD (by norm_num) hv e.nonneg e.budget.budget
      (fun _ x _ => F.a.vertical_cost hh htot x)
      (fun u => ((hm u).comp measurable_swap).aestronglyMeasurable) hpoint
    exact hb.1.symm.trans_le (hb.2.trans_eq (by unfold D; rw [div_eq_mul_inv]; ring))

include e in
theorem ProjectionData.residual {h T : ℝ} {y : ν → ℝ} (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hk : 0 < k) (hh : 0 ≤ H) (hv : 0 ≤ V) (htot : F.a.total H ≤ 2*V)
    (ho : F.Observables γ) (hm : ∀ l, Measurable (fun z : ℝ × ℝ => (F.P z.1 z.2).rate l))
    (hp : PhysicalRows γ h T F H₀ r S y) :
    IntegrableOn (Function.uncurry (rateError γ F H₀ S)) (strip 1 H) ∧
    (∫ z in strip 1 H, ‖rateError γ F H₀ S z.1 z.2‖) ≤
      (K*100^16*4*C*(σ*b^3)^2)*V*((N:ℝ)⁻¹)^16 := by
  obtain ⟨hi,hb⟩ := e.actual hg hc hk hh hv htot ho
  obtain ⟨hi',h'⟩ := hi.residual_iterated
    (rateError_measurable ho hg hc hm S).aestronglyMeasurable hp.residual
  exact ⟨hi',h'.trans hb⟩

/-- Anchoring on each time slice with the actual matrix mean. -/
theorem anchor_strip {J : ℝ≥0} {D : ℝ → ℝ} {B : ℝ}
    (hg : 1 < γ) (hh : 0 ≤ H)
    (hm : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R)
    (ho : F.Observables γ) (hu : ContinuousOn (Function.uncurry F.U) (Icc 0 H ×ˢ Icc (0:ℝ) 1))
    (hl : ∀ x, LipschitzOnWith J (fun t => trialZ γ F.U t x) (Icc 0 H))
    (hZ : ∀ t ∈ Icc 0 H, ∀ x, ‖trialZ γ F.U t x‖ ≤ B)
    (hA : ∀ t ∈ Icc 0 H, IsUnit (F.A t) ∧ ‖(F.A t)⁻¹‖ ≤ B)
    (hi : IntegrableOn D (Ioo 0 H))
    (hp : ∀ᵐ t ∂dx H, PrimitiveBound (runSource γ F H₀ S t) (D t))
    (hd : ∀ᵐ t ∂dx H, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
      compatError (trialZ γ F.U) (runPhi F) t x - compatError (trialZ γ F.U) (runPhi F) t y =
        ∫ z in y..x, runSource γ F H₀ S t z) :
    let E := compatError (trialZ γ F.U) (runPhi F)
    IntegrableOn (fun z => ‖E z.1 z.2‖) (strip 1 H) ∧
      (∫ z in strip 1 H, ‖E z.1 z.2‖) ≤ 2*B^2*(∫ t in Ioo 0 H, D t) := by
  intro E
  have he := hm.compat_integrable hg hh (fun l => (ho.vel l).aestronglyMeasurable)
    (fun l => (ho.field l).aestronglyMeasurable) hu hl
  refine ⟨he,?_⟩
  have hE : IntegrableOn (fun z => ‖E z.1 z.2‖) (strip 1 H) := he
  rw [IntegrableOn,Measure.volume_eq_prod,strip,← Measure.prod_restrict] at hE
  rw [Measure.volume_eq_prod,strip,← Measure.prod_restrict,integral_prod _ hE,← integral_const_mul]
  apply integral_mono_ae hE.integral_prod_left (hi.const_mul _)
  have hzero := hm.mean_zero hh hl
  unfold dx at hp hd hzero
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hp,hd,hzero] with t ht hpt hdt hzt
  have ht' := Ioo_subset_Icc_self ht
  have hcont : Continuous (trialZ γ F.U t) :=
    continuous_iff_continuousAt.mpr fun x => (hm.spatial t ht' x).continuousAt
  exact hpt.anchor (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    hzt.2 (hm.mean t ht') (hA t ht').1 (fun x _ => hZ t ht' x)
    (hA t ht').2 (hpt.integrable_of_increments hdt) hdt

section PositiveParts

variable {m f : ℝ → ℝ}

private theorem primitive_data (hf : IntegrableOn f (Icc 0 H)) (hh : 0 ≤ H) (A : ℝ) :
    let g := fun t => A + ∫ s in (0:ℝ)..t, f s
    ContinuousOn g (Icc 0 H) ∧ ∀ a ∈ Icc 0 H, ∀ b ∈ Icc 0 H, a ≤ b →
      g b - g a = ∫ s in a..b, f s := by
  intro g
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr hf
  constructor
  · have hc := (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
    rw [uIcc_of_le hh] at hc
    exact continuousOn_const.add hc
  intro a ha b hb hab
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
    (hf.mono_set (Icc_subset_Icc_right ha.2))
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hf.mono_set (Icc_subset_Icc ha.1 hb.2))
  unfold g
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  ring

/-- On a negative excursion the forward derivative is nonnegative.
Use the last zero before the proposed negative value. -/
theorem exact_forward (hf : IntegrableOn f (Icc 0 H)) (hm : 0 ≤ m 0)
    (hc : ∀ t ∈ Icc 0 H, m t = max (m 0 + ∫ s in (0:ℝ)..t, f s) 0)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 H), m s = 0 → 0 ≤ f s)
    (t : ℝ) (ht : t ∈ Icc 0 H) : m t = m 0 + ∫ s in (0:ℝ)..t, f s := by
  rw [hc t ht]
  apply max_eq_left
  let g := fun u => m 0 + ∫ s in (0:ℝ)..u, f s
  obtain ⟨hcont,hinc⟩ := primitive_data hf (ht.1.trans ht.2) (m 0)
  have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
  have hclosed : IsClosed (Icc 0 t ∩ g ⁻¹' Ici 0) :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcomp := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have h₀ : 0 ≤ g 0 := by simpa [g] using hm
  obtain ⟨b,⟨hb,hb'⟩,hmax⟩ := hcomp.exists_isGreatest ⟨0,left_mem_Icc.mpr ht.1,h₀⟩
  have hsign : 0 ≤ ∫ u in b..t, f u := by
    rw [intervalIntegral.integral_of_le hb.2]
    apply integral_nonneg_of_ae
    have hsub' : Ioc b t ⊆ Icc 0 H := Ioc_subset_Icc_self.trans (Icc_subset_Icc hb.1 ht.2)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hs,
      ae_restrict_mem measurableSet_Ioc] with u hu hmem
    have hgl : g u ≤ 0 := by
      by_contra! h
      exact hmem.1.not_ge (hmax ⟨⟨hb.1.trans hmem.1.le,hmem.2⟩,h.le⟩)
    exact hu ((hc u (hsub' hmem)).trans (max_eq_right hgl))
  rw [← hinc b (hsub hb) t ht hb.2] at hsign
  exact le_trans (show 0 ≤ g b from hb') (sub_nonneg.mp hsign)

/-- A compensator is integrated from terminal mass zero, and its
derivative is nonpositive when clipped. Use the next zero. -/
theorem exact_backward (hf : IntegrableOn f (Icc 0 H))
    (hc : ∀ t ∈ Icc 0 H, m t = max (-(∫ s in t..H, f s)) 0)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 H), m s = 0 → f s ≤ 0)
    (t : ℝ) (ht : t ∈ Icc 0 H) : m t = m 0 + ∫ s in (0:ℝ)..t, f s := by
  let A := -(∫ s in (0:ℝ)..H, f s)
  let g := fun u => A + ∫ s in (0:ℝ)..u, f s
  have hh := ht.1.trans ht.2
  obtain ⟨hcont,hinc⟩ := primitive_data hf hh A
  have hz : g H = 0 := neg_add_cancel _
  have hg (s) (h : s ∈ Icc 0 H) : m s = max (g s) 0 := by
    have he : g H - g s = ∫ u in s..H, f u := hinc s h H (right_mem_Icc.mpr hh) h.2
    rw [hc s h,← he,hz,zero_sub,neg_neg]
  have he (s) (h : s ∈ Icc 0 H) : m s = g s := by
    rw [hg s h]
    apply max_eq_left
    have hsub : Icc s H ⊆ Icc 0 H := Icc_subset_Icc_left h.1
    have hclosed : IsClosed (Icc s H ∩ g ⁻¹' Ici 0) :=
      (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcomp := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨b,⟨hb,hb'⟩,hmin⟩ := hcomp.exists_isLeast ⟨H,right_mem_Icc.mpr h.2,hz.ge⟩
    have hsign : (∫ u in s..b, f u) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hb.1,integral_Ioc_eq_integral_Ioo]
      apply integral_nonpos_of_ae
      have hsub' : Ioo s b ⊆ Icc 0 H := Ioo_subset_Icc_self.trans (Icc_subset_Icc h.1 hb.2)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hs,
        ae_restrict_mem measurableSet_Ioo] with u hu hmem
      have hgl : g u ≤ 0 := by
        by_contra! h'
        exact hmem.2.not_ge (hmin ⟨⟨hmem.1.le,hmem.2.le.trans hb.2⟩,h'.le⟩)
      exact hu ((hg u (hsub' hmem)).trans (max_eq_right hgl))
    rw [← hinc s h b (hsub hb) hb.1] at hsign
    exact le_trans (show 0 ≤ g b from hb') (sub_nonpos.mp hsign)
  rw [he t ht,he 0 (left_mem_Icc.mpr hh)]
  simp [g]

end PositiveParts

/-- The three fixed mass coordinates use the paper's two directions.
The local source sign is the sign of the ad entry in (7.13).
J enumerates the compensators, so a target cannot be charged. -/
def FixedRows (γ h B : ℝ) (F : MeshRun (Fin d) κ ν k n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*k) ≃ ν) (S : Finset κ) (y : ν → ℝ) : Prop :=
  ∃ J : Finset (Fin d),
    (∀ l ∈ J, ∀ t ∈ Icc 0 H, F.a.m l t = max (-(∫ s in t..H, spaceRate F.P (la l) s)) 0) ∧
    (∀ l ∉ J, ∀ t ∈ Icc 0 H, F.a.m l t =
      max (F.a.signedMass (spaceRate F.P ∘ la) l t) 0) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∃ Q : JointBook (Fin d) κ ν, ∃ Tad Tak Tkd,
      (F.P t x).rate = Q.jointRate ∧
      Q.JointRules h B (F.a.labelDensity t x) (F.d.labelDensity t x)
        (F.k.labelDensity t x) (meshColumns γ F H₀ S t) Tad Tak Tkd ∧
      Step F.a F.d Q y (meshWidth 0 k) t x ∧
      (x ∈ Ioo (0:ℝ) 1 → Targets γ F H₀ r t x Tad Tak Tkd) ∧
      (∀ l i, 0 ≤ Q.yad l i) ∧ ∀ l ∉ J, Q.amount l = 0

/-- The finite run uses the paired probabilities in Sharp12. The
uniform local row bound T is fixed before varying the mesh. -/
structure FiniteRun (γ V T : ℝ) (F : MeshRun (Fin d) κ ν k n H)
    (H₀ φ : ℝ → ℝ) (r : Fin (10*k) ≃ ν) (S : Finset κ)
    (y : ν → ℝ) : Prop where
  motion : BookMotion F.a F.d F.k γ (reference γ) F.U F.A F.v F.m F.R
  plan : Shapes F.a F.d F.k y φ (meshWidth 0 k)
  speed : SharedSpeed F.a H₀ (meshWidth 0 k)
  rows : ∀ l, Measurable (fun z : ℝ × ℝ => (F.P z.1 z.2).rate l)
  obs : F.Observables γ
  fixed : FixedRows γ (stateMatrix γ (reference γ) 0 0) T F H₀ r S y
  bd : F.d.Balances (spaceRate F.P ∘ ld)
  bk : F.k.Balances (spaceRate F.P ∘ lk)
  initial : bandsMass F.a F.d F.k 0 ≤ V
  generators : MeshGenerators γ F H₀ S
  centers : ∀ᵐ t ∂dx H, CenterFlow F t
  continuous : ContinuousOn (Function.uncurry F.U) (Icc 0 H ×ˢ Icc (0:ℝ) 1)
  sameA : ∀ t ∈ Icc 0 H, ∀ x l j, F.a.labelDensity t x l * F.a.labelDensity t x j ≠ 0 →
    F.v t (la l) = F.v t (la j) ∨ F.R t (la l) = F.R t (la j)
  sameD : ∀ t ∈ Icc 0 H, ∀ x i j, F.d.labelDensity t x i * F.d.labelDensity t x j ≠ 0 →
    F.v t (ld i) = F.v t (ld j) ∨ F.R t (ld i) = F.R t (ld j)

variable {T : ℝ} {y : ν → ℝ}
    (f : FiniteRun γ V T F H₀ φ r S y)


include f in
theorem FiniteRun.physical :
    PhysicalRows γ (stateMatrix γ (reference γ) 0 0) T F H₀ r S y := by
  obtain ⟨_,_,_,hr⟩ := f.fixed
  filter_upwards [hr] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨Q,_,_,_,he,hj,hs,hx,_⟩ := hx
  exact ⟨Q,_,_,_,he,hj,hs,hx⟩

include f in
theorem FiniteRun.rate_int (hT : 0 < T) (l : Labels (Fin d) κ ν) :
    IntegrableOn (spaceRate F.P l) (Icc 0 H) := by
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hi : Integrable (fun z : ℝ × ℝ => (F.P z.1 z.2).rate l)
      ((volume.restrict (Icc 0 H)).prod volume) := by
    apply integrable_of_iterated_bound (f.rows l).aestronglyMeasurable
      ((((F.a.band_product_integrable F.d).add (F.a.band_product_integrable F.k)).add
        (F.k.band_product_integrable F.d)).const_mul (spendCoeff (stateMatrix γ (reference γ) 0 0) T))
    filter_upwards [f.physical.cost,ae_restrict_mem measurableSet_Icc] with t ht ht'
    filter_upwards [ht] with x hx
    have hcost := hx.cost h₀ hT.le (F.a.density_pos ht' x)
      (F.d.density_pos ht' x) (F.k.density_pos ht' x)
    exact (Finset.single_le_sum (f := fun j => |(F.P t x).rate j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ l)).trans hcost
  exact hi.integral_prod_left

/- All three clipped balances become exact. For a backward label
we obtain the initial mass by evaluating the final-value equation
at zero, without postulating any forward update on that label. -/
include f in
theorem FiniteRun.balances (hh : 0 ≤ H) (hT : 0 < T) :
    ExactMass F.a F.d F.k F.P := by
  obtain ⟨J,hback,hfront,hr⟩ := f.fixed
  intro t ht
  refine ⟨fun l => ?_,fun i => ?_,fun v => ?_⟩
  · have ha0 : ∀ᵐ s ∂volume.restrict (Icc 0 H), F.a.m l s = 0 →
        spaceRate F.P (la l) s ≤ 0 ∧ (l ∉ J → spaceRate F.P (la l) s = 0) := by
      filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with s hrows hmem
      intro hzero
      have hx : ∀ᵐ x, (F.P s x).rate (la l) ≤ 0 ∧ (l ∉ J → (F.P s x).rate (la l) = 0) := by
        filter_upwards [hrows] with x hx
        obtain ⟨Q,_,_,_,heq,he,_,_,hy,hj⟩ := hx
        have ha := F.a.density_pos hmem x
        have hd := F.d.density_pos hmem x
        have hk := F.k.density_pos hmem x
        have hz : ¬ 0 < F.a.labelDensity s x l := by simp [TrialBand.labelDensity,hzero]
        have had (j : κ) : Q.ad l j = 0 := by
          by_contra h
          exact hz ((he.ad l j).inputs_pos (Or.inl rfl) (ha l) (hd j) (Or.inl h)).1
        have hak (j : ν) : Q.ak l j = 0 := by
          by_contra h
          exact hz ((he.ak l j).inputs_pos (Or.inl rfl) (ha l) (hk j) (Or.inl h)).1
        rw [heq,JointBook.left,show Q.gain l = 0 by simp [JointBook.gain,had,hak],zero_sub]
        exact ⟨neg_nonpos.mpr (he.amount_nonneg hd hk l),fun h => by rw [hj l h,neg_zero]⟩
      exact ⟨integral_nonpos_of_ae (hx.mono fun _ h => h.1),fun h =>
        integral_eq_zero_of_ae (hx.mono fun _ hz => hz.2 h)⟩
    by_cases hl : l ∈ J
    · exact exact_backward (f.rate_int hT (la l)) (hback l hl)
        (ha0.mono fun _ h h' => (h h').1) t ht
    · exact exact_forward (f.rate_int hT (la l)) (F.a.pos l 0 (left_mem_Icc.mpr hh))
        (hfront l hl) (ha0.mono fun _ h h' => ((h h').2 hl).ge) t ht
  · refine exact_forward (f.bd.1 i) (F.d.pos i 0 (left_mem_Icc.mpr hh))
      (F.d.signed_balance f.bd hh i).2.2.1 ?_ t ht
    filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with s hrows hmem
    intro hzero
    apply integral_nonneg_of_ae
    filter_upwards [hrows] with x hx
    obtain ⟨Q,_,_,_,heq,he,_,_,hy,hj⟩ := hx
    have ha := F.a.density_pos hmem x
    have hd := F.d.density_pos hmem x
    have hk := F.k.density_pos hmem x
    have hz : ¬ 0 < F.d.labelDensity s x i := by simp [TrialBand.labelDensity,hzero]
    have had (l : Fin d) : Q.ad l i = 0 := by
      by_contra h
      exact hz ((he.ad l i).inputs_pos (Or.inl rfl) (ha l) (hd i) (Or.inl h)).2
    have hkd (r : ν) : Q.kd r i = 0 := by
      by_contra h
      exact hz ((he.kd r i).inputs_pos (Or.inr rfl) (hk r) (hd i) (Or.inl h)).2
    rw [heq,JointBook.right,show Q.input i = 0 by simp [JointBook.input,had,hkd],zero_add]
    apply mul_nonneg (he.weights.full.2.1 i)
    refine add_nonneg (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => ?_)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun r _ => ?_)
    · apply mul_nonneg
      · rcases he.flag l j with e|e <;> norm_num [e]
      · simpa using (he.ad l j).signed (Or.inl rfl) (ha l) (hd j)
    · simpa using (he.ak l r).signed (Or.inl rfl) (ha l) (hk r)
  · refine exact_forward (f.bk.1 v) (F.k.pos v 0 (left_mem_Icc.mpr hh))
      (F.k.signed_balance f.bk hh v).2.2.1 ?_ t ht
    filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with s hrows hmem
    intro hzero
    apply integral_nonneg_of_ae
    filter_upwards [hrows] with x hx
    obtain ⟨Q,_,_,_,heq,he,_,_,hy,hj⟩ := hx
    have ha := F.a.density_pos hmem x
    have hd := F.d.density_pos hmem x
    have hk := F.k.density_pos hmem x
    have hz : ¬ 0 < F.k.labelDensity s x v := by simp [TrialBand.labelDensity,hzero]
    have hak (l : Fin d) : Q.yak l v = 0 := by
      by_contra h
      exact hz ((he.ak l v).inputs_pos (Or.inl rfl) (ha l) (hk v) (Or.inr h)).2
    have hkd (i : κ) : Q.ykd v i = 0 := by
      by_contra h
      exact hz ((he.kd v i).inputs_pos (Or.inr rfl) (hk v) (hd i) (Or.inr h)).1
    rw [heq,JointBook.stationary]
    simp only [hak,hkd,Finset.sum_const_zero,add_zero]
    split
    · exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => hy l i
    · exact le_rfl

include f in
theorem FiniteRun.ba (hh : 0 ≤ H) (hT : 0 < T) :
    F.a.Balances (spaceRate F.P ∘ la) := by
  refine ⟨fun l => f.rate_int hT (la l),fun l t ht => ?_⟩
  have he := (f.balances hh hT t ht).1 l
  unfold TrialBand.signedMass at he
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc] at he
  rw [← he,max_eq_left (F.a.pos l t ht)]

/-- With a fixed coefficient bound T, choose a mesh-independent
smallness threshold for the quadratic total-mass bootstrap. -/
theorem spend_threshold {T : ℝ} (γ : ℝ) (hT : 0 < T) :
    ∃ β : ℝ, 0 < β ∧ ∀ V ∈ Ioc (0:ℝ) β,
      24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1 := by
  let C := 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hC : 0 < C := by unfold C spendCoeff; positivity
  refine ⟨(1/2)/C, by positivity, fun V hv => ?_⟩
  change C*V < 1
  rw [mul_comm]
  exact ((le_div_iff₀ hC).mp hv.2).trans_lt (by norm_num)

include f in
theorem FiniteRun.bounds (hh : 0 ≤ H) (hv : 0 < V) (hT : 0 < T)
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1) :
    Spend F.a F.d F.k F.P (stateMatrix γ (reference γ) 0 0) T ∧
    TrialBand.BandBounds F.a F.d F.k V ∧ bandsMass F.a F.d F.k H ≤ 2*V := by
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have ht := spend_of_rows f.physical.cost h₀ hT.le (f.ba hh hT) f.bd f.bk f.rows
  have he := ht.total hv h₀ hT.le hs f.initial H (right_mem_Icc.mpr hh)
  refine ⟨ht,TrialBand.band_bounds _ _ _ hh hv hs he,?_⟩
  unfold bandsMass
  linarith only [he,mul_lt_mul_of_pos_right hs hv]

/- Remove the extraneous generation hypothesis of Glass.run_mixing. -/
include f in
theorem FiniteRun.mixing (t) (ht : t ∈ Icc 0 H) (x : ℝ) :
    let Z := trialZ γ F.U t x
    Z * gasBracket (runR F t x) (runPhi F t x) * Z⁻¹ = -runMixSum γ F t x := by
  let rank : Labels (Fin d) κ ν → Fin 3 :=
    Sum.elim (Sum.elim (fun _ => 0) (fun _ => 2)) (fun _ => 1)
  let q := fun i => bandsQ F.a F.d F.k t i x
  have hr (i : Labels (Fin d) κ ν) : ∃ u v s, F.R t i = triLie u v s := by
    rcases i with (l|j)|u
    · exact ⟨_,_,_,(f.motion.left t ht l).2⟩
    · exact ⟨_,_,_,(f.motion.right t ht j).2⟩
    · exact ⟨_,_,_,(f.motion.fixed t ht u).1⟩
  have hs (i j : Labels (Fin d) κ ν) (he : rank i = rank j) :
      q i * q j = 0 ∨ F.v t i = F.v t j ∨ F.R t i = F.R t j := by
    rcases i with (l|u)|k <;> rcases j with (l'|u')|k' <;> simp [rank] at he
    · exact or_iff_not_imp_left.mpr (f.sameA t ht x l l')
    · exact or_iff_not_imp_left.mpr (f.sameD t ht x u u')
    · exact Or.inr (Or.inl ((f.motion.fixed t ht k).2.trans (f.motion.fixed t ht k').2.symm))
  have hm := Glass.mixing (gasMatrix_isUnit γ (Real.log (pressure γ (F.U t x)))
    (F.U t x 1) (entropy γ (F.U t x))) rank q (F.v t) (F.R t) hr hs
  have hrank (B : Labels (Fin d) κ ν → Labels (Fin d) κ ν → GasMatrix) :
      (∑ i, ∑ j, if rank i < rank j then B i j else 0) =
        (∑ l, ∑ i, B (la l) (ld i)) + (∑ l, ∑ u, B (la l) (lk u)) +
          (∑ u, ∑ i, B (lk u) (ld i)) := by
    simp [Labels,Fintype.sum_sum_type,la,ld,lk,rank,Finset.sum_add_distrib,
      show (0:Fin 3) < 2 by decide,show (1:Fin 3) < 2 by decide]
    exact add_right_comm _ _ _
  rw [hrank] at hm
  exact hm

/- Given the two integrated scalar budgets, construct the primitive
of the whole source. No primitive estimate is an input here. -/
include f e in
theorem FiniteRun.primitives {A B D M : ℝ} (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hk : 0 < k) (hh : 0 ≤ H) (hv : V ∈ Icc (0:ℝ) (1/2))
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hM : 0 < M)
    (hZ : ∀ t ∈ Icc 0 H, ∀ x, ‖trialZ γ F.U t x‖ ≤ M ∧ ‖(trialZ γ F.U t x)⁻¹‖ ≤ M)
    (htot : bandsMass F.a F.d F.k H ≤ 2*V)
    (hbase : ∀ t ∈ Icc 0 H, ∀ l, Integrable (baseDensity γ F H₀ S t l) ∧
      (∫ x, ‖baseDensity γ F H₀ S t l x‖) ≤ A)
    (hsupport : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ l, (F.P t x).rate l ≠ 0 →
      |x - bandsCenter F.a F.d F.k t l| ≤ 4*√(meshWidth 0 k))
    (hrates : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ l, Integrable (fun x => (F.P t x).rate l))
    (hri : IntegrableOn (rateTotal F.P) (Icc 0 H))
    (hrb : (∫ t in Icc 0 H, rateTotal F.P t) ≤ B*V^2)
    (hci : IntegrableOn (cutSpeedSum γ (groupWeight H₀ (meshWidth 0 k) (fun i => F.a.X i 0))
      (fun t i => F.a.m i t)) (Ioo 0 H))
    (hcb : (∫ t in Ioo 0 H, cutSpeedSum γ
      (groupWeight H₀ (meshWidth 0 k) (fun i => F.a.X i 0)) (fun t i => F.a.m i t) t) ≤ D*V^3)
    (hconst : 0 < C) (hcut : 0 < K) (hscale : σ*b^3 ≤ 1) :
    ∃ G : ℝ → ℝ, IntegrableOn G (Ioo 0 H) ∧
      (∫ t in Ioo 0 H, G t) ≤
        (16*(M^2*A)*B + 2*M^2*D + K*100^16*4*C)*V*(√(meshWidth 0 k)+((N:ℝ)⁻¹)^16) ∧
      ∀ᵐ t ∂dx H, PrimitiveBound (runSource γ F H₀ S t) (G t) := by
  let w := meshWidth 0 k
  have hw := f.plan.small
  have hcont (t) (ht : t ∈ Icc 0 H) : Continuous (trialZ γ F.U t) :=
    continuous_iff_continuousAt.mpr fun x => (f.motion.spatial t ht x).continuousAt
  have hmove : ∀ᵐ t ∂volume.restrict (Icc 0 H), Integrable (moved γ F H₀ S t) ∧
      PrimitiveBound (moved γ F H₀ S t) (16*√w*(M^2*A)*rateTotal F.P t) := by
    filter_upwards [hrates,hsupport,ae_restrict_mem measurableSet_Icc] with t hrt hst ht
    refine moved_slice hg hw.1.le hrt (fun l => ?_) hst
      (f.plan.column_support (F := F) hc f.speed S t ht)
    exact conjugate_variation (Z := trialZ γ F.U t) (hcont t ht)
      (fun x => gasMatrix_isUnit _ _ _ _) (fun x => (hZ t ht x).1)
      (fun x => (hZ t ht x).2) (hbase t ht l).1 (hbase t ht l).2
  have ha : F.a.total H ≤ 2*V := by
    unfold bandsMass at htot
    have h := right_mem_Icc.mpr hh
    linarith [F.d.nonneg_total h,F.k.nonneg_total h]
  obtain ⟨hr,hcl⟩ := e.residual hg hc hk hh hv.1 ha f.obs f.rows f.physical
  have hmov := (hri.mono_set Ioo_subset_Icc_self).const_mul (16*√w*(M^2*A))
  have hct := (hci.const_mul (2*M^2)).const_mul w
  obtain ⟨G,hi,he,hp⟩ := source_primitives (F := F) f.motion hmov hct hmove
    (fun t ht => cut_aggregate hk hc hw ht f.speed f.plan.kernel
      (fun l => (f.plan.left l).2) (hcont t ht) (fun x => gasMatrix_isUnit _ _ _ _)
      hM.le (fun x => (hZ t ht x).1) (fun x => (hZ t ht x).2)) hr
  refine ⟨G,hi,he.trans_le ?_,hp⟩
  rw [integral_const_mul,integral_const_mul,integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,← integral_Icc_eq_integral_Ioc]
  have hvel : V ∈ Icc (0:ℝ) 1 := ⟨hv.1,by linarith [hv.2]⟩
  have hM₀ := e.budget.scale
  have hb₀ := e.budget.strength
  have hpow : (σ*b^3)^2 ≤ 1 := pow_le_one₀ (by positivity) hscale
  have hclip : (∫ z in strip 1 H, ‖rateError γ F H₀ S z.1 z.2‖) ≤
      (K*100^16*4*C)*V*(((N:ℝ)⁻¹)^8)^2 := by
    rw [← pow_mul]
    have hv₀ := hv.1
    refine hcl.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hpow) hv₀) (by positivity)
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hrb (by positivity : 0 ≤ 16*√w*(M^2*A)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcb
      (by positivity : 0 ≤ 2*M^2)) hw.1.le)) hclip).trans ?_
  have hcost := source_cost (M := ((N:ℝ)⁻¹)^8) hvel hw
    (by positivity : 0 < 16*(M^2*A)*B) (by positivity : 0 < 2*M^2*D)
    (by positivity : 0 < K*100^16*4*C)
  exact (show _ = _ by unfold w; ring).trans_le
    (hcost.trans_eq (by rw [← pow_mul]))

set_option maxHeartbeats 2500000 in
/-- (9.8) with a constant independent of both mesh size and principal count.
The signed balances follow from the clipped updates in both time directions.
Field regularity, increments and integrated source estimates follow. -/
theorem compatibility_strip (hT : 0 < T) (hg : 1 < γ) (hh : 0 ≤ H) (hc : IsCutProfile H₀)
    (hC : 0 < C) (hK : 0 < K) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ V ∈ Ioc (0:ℝ) δ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ L a : ℝ},
      0 < k → σ*b^3 ≤ 1 → FiniteRun γ V T F H₀ φ r S y →
      ProjectionData γ F H₀ r N z P W b σ C K L a →
      let E := compatError (trialZ γ F.U) (runPhi F)
      IntegrableOn (fun z => ‖E z.1 z.2‖) (strip 1 H) ∧
      (∫ z in strip 1 H, ‖E z.1 z.2‖) ≤ B*V*(√(meshWidth 0 k)+((N:ℝ)⁻¹)^16) := by
  have hu : IsUnit (stateMatrix γ (reference γ)) := gasMatrix_isUnit _ _ _ _
  obtain ⟨r₀,M,hr₀,_,hM₁,hinv⟩ := uniform_inverse hu
  have hM : 0 < M := one_pos.trans_le hM₁
  obtain ⟨α,hα,hsmall⟩ := trial_matrix_small hg hh (reference γ) hr₀
  obtain ⟨β,hβ,htrial⟩ := spend_threshold γ hT
  obtain ⟨D,hD,hcut⟩ := cut_bound hg hc
  obtain ⟨A,hA,hbase⟩ := base_variation hg hc
  obtain ⟨R,hR,hlabel⟩ := label_bounds hg
  let B := 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hB : 0 < B := by unfold B spendCoeff; positivity
  refine ⟨min (min α β) (min (1/4) (1/(4*R))),
    2*M^2*(16*(M^2*A)*B + 2*M^2*D + K*100^16*4*C),by positivity,by positivity,?_⟩
  intro V hV κ ν _ _ N k n d F r S y φ z P W b σ L a hk hscale f e E
  have hv := hV.1.le
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hV.2
  obtain ⟨ha,hb⟩ := le_min_iff.mp h₁
  obtain ⟨hs,hR'⟩ := le_min_iff.mp h₂
  obtain ⟨ht,hstrength,htot⟩ := f.bounds hh hV.1 hT (htrial V ⟨hV.1,hb⟩)
  have hsys := f.motion.preliminary (right_mem_Icc.mpr hh) hV.1 htot
  have hz := hsmall V ⟨hv,ha⟩ hsys
  have hZ (t) (ht : t ∈ Icc 0 H) (x) := (hinv _ (hz t ht x)).2
  have hmean (t) (hmem : t ∈ Icc 0 H) : IsUnit (F.A t) ∧ ‖(F.A t)⁻¹‖ ≤ M := by
    let Z := trialZ γ F.U t
    have hcont : Continuous Z := continuous_iff_continuousAt.mpr fun x =>
      (f.motion.spatial t hmem x).continuousAt
    have hi : IntegrableOn Z (Ioo 0 1) := hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h := norm_setIntegral_le_of_norm_le_const
      (f := fun x => Z x - stateMatrix γ (reference γ)) (C := r₀)
      (show volume (Ioo (0:ℝ) 1) < ⊤ by simp [Real.volume_Ioo]) (fun x _ => hz t hmem x)
    have hm : (∫ x in Ioo (0:ℝ) 1, Z x) = F.A t := f.motion.mean t hmem
    rw [integral_sub hi (integrable_const _),hm,setIntegral_const,
      Real.volume_real_Ioo_of_le zero_le_one,sub_zero,one_smul,mul_one] at h
    exact ⟨(hinv _ h).1,(hinv _ h).2.2⟩
  obtain ⟨ha',hd',hk'⟩ := ht.smooth_labels hh h₀ hT.le f.plan
  have hm := MeshGenerators.local_mix hg hc f.motion f.generators ha' hd' hk'
  have hvar := hm.variation
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.2)
    (fun t ht i => (bandsQ_spec F.a F.d F.k ht i).2.1)
  have hR'' := (le_div_iff₀ (by positivity : 0 < 4*R)).mp hR'
  obtain ⟨J₀,hl⟩ := hsys.time_lipschitz hv (by linarith only [hs]) hR
    (by linarith only [hR'']) (fun D h => (hlabel D h).1) hM.le
    (fun t ht x => (hZ t ht x).1) hvar
  have hex := f.balances hh hT
  have hmass : ∀ᵐ t ∂dx H, MassFlow F t :=
    (ae_all_iff.mpr (TrialBand.exact_derivative hh (f.ba hh hT) (fun t h => (hex t h).1))).and
      ((ae_all_iff.mpr (TrialBand.exact_derivative hh f.bd (fun t h => (hex t h).2.1))).and
        (ae_all_iff.mpr (TrialBand.exact_derivative hh f.bk (fun t h => (hex t h).2.2))))
  have hinc := paired_run_increment hg hh hc f.motion f.plan f.generators ha' hd' hk' hl
    hmass f.centers f.mixing
  obtain ⟨hic,hbc,_⟩ := hcut _ f.plan.small.1 V H (by linarith only [hs]) hh
    (orderedGap (fun l => F.a.X l 0)) F.a hstrength.ta
  obtain ⟨hir,hit,hbt⟩ := ht.rate_integral hstrength h₀ hT.le
  obtain ⟨G,hi,hbG,hp⟩ := f.primitives e hg hc hk hh ⟨hv,by linarith only [hs]⟩
    hA hB hD hM hZ htot
    (fun t h => hbase F S t h ((hsys.mass t h).trans (by linarith only [hs])))
    (f.physical.support f.plan) hir hit hbt hic hbc hC hK hscale
  obtain ⟨hiE,hE⟩ := anchor_strip hg hh f.motion f.obs f.continuous hl
    (fun t h x => (hZ t h x).1) hmean hi hp hinc
  exact ⟨hiE,hE.trans ((mul_le_mul_of_nonneg_left hbG
    (by positivity : 0 ≤ 2*M^2)).trans_eq (by ring))⟩

/-- Data at an assigned fixed point. The inequality for weights is just
the lower side of (9.3), since the base weights are nonnegative.
No cut, bracket or projection estimates occur among the hypotheses. -/
structure AssignedGrid (γ : ℝ) (F : MeshRun (Fin d) κ ν k n H)
    (H₀ φ : ℝ → ℝ) (r : Fin (10*k) ≃ ν) (y : ν → ℝ) (N : ℕ) (z : ℕ → ℝ)
    (P : ℝ → ℕ → ℝ) (W : Fin (10*k) → ℝ) (b σ C K a h c G : ℝ) : Prop where
  mesh : 0 < k
  count : 0 < N
  centers : ∀ u, y (r u) = meshCenter k u
  nonneg : ∀ u, 0 ≤ W u
  budget : Bounds b σ (∑ u, W u) C K (amountCoeff γ h c G)⁻¹ a (meshWidth 0 k)
  speeds : ∀ t ∈ Ioo 0 H, ∀ l, 1/2 ≤ F.v t (la l)
  weights : ∀ u, ∀ t ∈ Ioo 0 H,
    meshWidth 0 k * (((theta count z (P t) (meshCenter k u))^8)⁻¹)^2 *
      bandCost F.a H₀ φ (meshWidth 0 k) (meshCenter k u) t ≤ W u
  cell : ∀ u, ∃ R B : ℝ → ℝ,
    CellRun γ h c G H (meshWidth 0 k) b σ (∑ v, W v) (W u) (meshCenter k u)
      N z (fun i t => P t i) φ (F.k.m (r u)) R B

private theorem remove_weight {w θ X A : ℝ} (hθ : 0 < θ)
    (he : w * ((θ^8)⁻¹)^2 * X ≤ A) : w*X ≤ A*θ^16 := by
  rw [inv_pow,← pow_mul] at he
  refine (div_le_iff₀ (pow_pos hθ 16)).mp ?_
  exact (show w*X/θ^16 = w*(θ^(8*2))⁻¹*X by rw [div_eq_mul_inv]; ring).trans_le he

set_option maxHeartbeats 1800000 in
/-- The independent constants K (cut) and a (bracket) are chosen
before selecting a mesh or a number of principals. They are derived
from the trial estimates for the very same run. -/
theorem projection_of_grid (hT : 0 < T) (hg : 1 < γ) (hh : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ δ K a : ℝ, 0 < δ ∧ 0 < K ∧ 0 < a ∧ ∀ V ∈ Ioc (0:ℝ) δ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ C h c G : ℝ},
      FiniteRun γ V T F H₀ φ r S y →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      ProjectionData γ F H₀ r N z P W b σ C K (amountCoeff γ h c G)⁻¹ a := by
  have hp : reference γ 1 = 0 := rfl
  have hu : IsUnit (stateMatrix γ (reference γ)) := gasMatrix_isUnit _ _ _ _
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  obtain ⟨r₀,M,hr₀,_,hM₁,hinv⟩ := uniform_inverse hu
  have hM : 0 < M := one_pos.trans_le hM₁
  obtain ⟨α,hα,hsmall⟩ := trial_matrix_small hg hh (reference γ) hr₀
  obtain ⟨β,hβ,href⟩ := spend_threshold γ hT
  obtain ⟨D,hD,hcut⟩ := group_cut hg
  obtain ⟨ρ,hρ,hcols⟩ := uniform_columns hg hp hh
  obtain ⟨δ,a,_,hδ,ha,_,hbr⟩ := bracket_cost hg h₀
  refine ⟨min (min α β) (min (1/2) (min ρ (δ/2))), M^2*(2*D),a,
    by positivity,by positivity,ha,?_⟩
  intro V hV κ ν _ _ N k n d F r S y φ z P W b σ C h c G f g
  have hv := hV.1.le
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hV.2
  obtain ⟨hα',hβ'⟩ := le_min_iff.mp h₁
  obtain ⟨hη',h₃⟩ := le_min_iff.mp h₂
  obtain ⟨hρ',hδ'⟩ := le_min_iff.mp h₃
  have hend := right_mem_Icc.mpr hh
  obtain ⟨_,hband,htot⟩ := f.bounds hh hV.1 hT (href V ⟨hV.1,hβ'⟩)
  have hsys := f.motion.preliminary hend hV.1 htot
  have hz := hsmall V ⟨hv,hα'⟩ hsys
  have hgroup (t) (hx : t ∈ Icc 0 H) (l : Fin d) :
      GroupBounds γ D H₀ (meshWidth 0 k) (fun i => F.a.X i 0) (fun i => F.a.m i t) t l := by
    apply hcut hc f.plan.small.1 _ _ _ _ (fun i => F.a.pos i t hx)
    refine le_trans (Finset.sum_le_sum ?_) (hband.ta.trans (by linarith only [hη']))
    intro j _
    have hr := F.a.running hend j
    split
    · exact hr.2 t hx
    exact hr.1
  obtain ⟨_,_,e₀⟩ := g.cell ⟨0,Nat.mul_pos (by decide) g.mesh⟩
  refine ⟨g.count,e₀.schedule,g.nonneg,g.budget,?_⟩
  intro u x hx t ht l
  obtain ⟨_,_,e⟩ := g.cell u
  have ht' := Ioo_subset_Icc_self ht
  have hd : F.k.labelDensity t x (r u) =
      contactDensity (F.k.m (r u)) φ (meshWidth 0 k) (meshCenter k u) t x := by
    rw [TrialBand.labelDensity,(f.plan.stationary _).2.1,
      (f.plan.stationary _).2.2 t ht',g.centers]
    rfl
  rw [hd]
  apply e.point C ht' (meshCenter_dist g.mesh u hx) (F.a.density_pos ht' x l)
  · rw [← hd]
    have hx' := (hcols V ⟨hv,hρ'⟩ hend hsys t ht').2 x
    have hmt := (bandsMass_mono F.a F.d F.k ht' hend ht'.2).trans htot
    have hm := (f.motion.fields ht' hmt).1 l
    have hs : |F.m t (la l)| ≤ δ := by
      rw [abs_of_nonneg hm.1]
      exact hm.2.trans (by linarith only [hδ'])
    obtain ⟨hk,hv₀⟩ := f.motion.fixed t ht' (r u)
    have hvel : F.v t (la l) - F.v t (lk (r u)) ∈ Icc (1/2:ℝ) 3 := by
      rw [hv₀,sub_zero]
      exact ⟨g.speeds t ht l,((le_abs_self _).trans (f.motion.speed t ht' _)).trans
        (by norm_num)⟩
    have hbound := ((hbr _ 0 _ hs (by simpa using hδ.le) hx'
      (fun i => bandsQ F.a F.d F.k t i x) (F.v t) (F.R t) (la l) (lk (r u)) hvel
      (F.a.density_pos ht' x l) (F.k.density_pos ht' x (r u))).2.1
      (f.motion.left t ht' l).2 hk).1.1
    exact hbound.trans ((neg_le_abs _).trans (gasMatrix_entry_le _ 0 1))
  · intro hq
    have hZ (v) := (hinv _ (hz t ht' v)).2
    have hpos := F.a.group_cell_of_speed (u := u) hx hq f.plan.kernel
      (f.plan.left l).2 f.plan.small hc ht' f.speed.1 f.speed.2.1 (f.speed.2.2 l)
    have hout := group_correction_bound (U := F.U) (a := F.a) (y := meshCenter k u)
      ht' f.plan.kernel f.plan.small.1 hD.le hM.le
      (fun v => (hZ v).1) (fun v => (hZ v).2) (hgroup t ht' l) (fun i => (hpos i).1)
    have hθ : 0 < theta g.count z (P t) (meshCenter k u) :=
      e.width.trans_le (le_min (by linarith [e.narrow]) (e.mesh.trans (le_max_left _ _)))
    have hwt := remove_weight hθ (g.weights u t ht)
    exact (mul_le_mul_of_nonneg_left hout e.width.le).trans
      ((show _ = M^2*(2*D)*(meshWidth 0 k *
          bandCost F.a H₀ φ (meshWidth 0 k) (meshCenter k u) t) by ring).trans_le
        ((mul_le_mul_of_nonneg_left hwt (by positivity : 0 ≤ M^2*(2*D))).trans_eq (by ring)))

/-- (9.8) from the assigned waves and the cell weights. In particular
no residual, primitive estimate, or lower bound on the generated contact
density needs to be assumed. -/
theorem compatibility_of_grid (hT : 0 < T) (hg : 1 < γ) (hh : 0 ≤ H) (hc : IsCutProfile H₀)
    (hC : 0 < C) :
    ∃ δ B K a : ℝ, 0 < δ ∧ 0 < B ∧ 0 < K ∧ 0 < a ∧ ∀ V ∈ Ioc (0:ℝ) δ,
      ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {N k n d : ℕ}
        {F : MeshRun (Fin d) κ ν k n H} {r : Fin (10*k) ≃ ν}
        {S : Finset κ} {y : ν → ℝ}
        {φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Fin (10*k) → ℝ}
        {b σ h c G : ℝ},
      σ*b^3 ≤ 1 → FiniteRun γ V T F H₀ φ r S y →
      AssignedGrid γ F H₀ φ r y N z P W b σ C K a h c G →
      let E := compatError (trialZ γ F.U) (runPhi F)
      IntegrableOn (fun z => ‖E z.1 z.2‖) (strip 1 H) ∧
      (∫ z in strip 1 H, ‖E z.1 z.2‖) ≤ B*V*(√(meshWidth 0 k)+((N:ℝ)⁻¹)^16) := by
  obtain ⟨ε,K,a,hε,hK,ha,he⟩ := projection_of_grid hT hg hh hc
  obtain ⟨δ,B,hδ,hB,hs⟩ := compatibility_strip hT hg hh hc hC hK
  refine ⟨min ε δ,B,K,a,lt_min hε hδ,hB,hK,ha,?_⟩
  intro V hV κ ν _ _ N k n d F r S y φ z P W b σ h c G hscale f g
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hV.2
  exact hs V ⟨hV.1,h₂⟩ g.mesh hscale f (he V ⟨hV.1,h₁⟩ f g)

end Glass.Reverse12.Weighted

#print axioms Glass.Reverse12.Weighted.exact_backward
#print axioms Glass.Reverse12.Weighted.exact_forward
#print axioms Glass.Reverse12.Weighted.FiniteRun.balances
#print axioms Glass.Reverse12.Weighted.ProjectionData.actual
#print axioms Glass.Reverse12.Weighted.ProjectionData.residual
#print axioms Glass.Reverse12.Weighted.anchor_strip
#print axioms Glass.Reverse12.Weighted.FiniteRun.primitives
#print axioms Glass.Reverse12.Weighted.compatibility_strip

#print axioms Glass.Reverse12.Weighted.projection_of_grid
#print axioms Glass.Reverse12.Weighted.compatibility_of_grid

