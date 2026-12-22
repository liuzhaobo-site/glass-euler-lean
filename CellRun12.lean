import MarkedGrid12
import CellSource12

/-! Construct all CellRun data from a single fixed trajectory and
the assignment identities. No differentiability, source, growth or
contact estimate is required of the label assignment. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V W T K t x δ A b σ : ℝ} {L N n m : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {S : Finset κ} {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y : ν → ℝ}
    {J : Finset (Fin L)} {M : Schedule H N S J}
    {D : Fin L → κ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {weights : Fin (10*N) → ℝ}

private theorem obtain_flights (f : FiniteRun γ V T F H₀ φ r S y)
    (ha : ∀ s l, |F.v s (la l)-1| ≤ 1/4)
    (hd : ∀ s i, |F.v s (ld i)+1| ≤ 1/4)
    {l : Fin L} {i : κ} {z₀ : ℝ} (h₀ : F.d.X i 0 = H/2+32*z₀) :
    Flights H z₀ (F.a.X l) (F.d.X i) := by
  refine ⟨⟨_,F.a.lip l⟩,⟨_,F.d.lip i⟩,h₀,?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [f.centers] with s h
  exact ⟨_,_,h.1 l,h.2 i,by constructor <;> linarith [abs_le.mp (ha s l)],
    by constructor <;> linarith [abs_le.mp (hd s i)]⟩

theorem through_unique {z y : ℝ} {X Y : ℝ → ℝ} (h : Flights H z X Y)
    (hh : ∃ s ∈ Icc 0 H, X s = y ∧ Y s = y) : ∀ t ∈ Icc 0 H, Y t = y → X t = y := by
  obtain ⟨s,hs,hx,hy⟩ := hh
  intro t ht he
  have e : s = t := by
    rcases le_total s t with hst|hst
    · linarith only [hy,he,hst,(h.secants hs ht hst).2.1]
    linarith only [hy,he,hst,(h.secants ht hs hst).2.1]
  rwa [← e]

set_option maxHeartbeats 500000 in
theorem cell_actual (hg : 1 < γ) (hH : 2048 ≤ H) (hc : IsCutProfile H₀)
    (cal : Calibrated γ (stateMatrix γ (reference γ) 0 0) δ A T)
    (hv : V ∈ Ioc (0:ℝ) (1/24))
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (hK : 8*(2*T/(stateMatrix γ (reference γ) 0 0))*V ≤ 1) (hT : 8*(36*T)*V ≤ 1)
    (g : Fixed γ V F H₀ φ r S y J M D)
    (site : SiteRun γ V T F H₀ φ r S y J M.d.time)
    (he : ∀ s ∈ Ico 0 H, Slice γ V (stateMatrix γ (reference γ) 0 0) δ F s)
    (hctrl : UniformColumns γ H V (reference γ))
    (ha : ∀ s l, |F.v s (la l)-1| ≤ 1/4)
    (hd : ∀ s i, |F.v s (ld i)+1| ≤ 1/4)
    (hz : Glass.Reverse12.Schedule z) (hm : 0 < m)
    (hw : meshWidth 0 N ≤ 1/(m:ℝ)) (hmark : Marked F J S D m z P weights b σ) :
    ∀ v, ∃ R B : ℝ → ℝ, CellRun γ (stateMatrix γ (reference γ) 0 0) A 1 H
      (meshWidth 0 N) b σ (∑ i, weights i) (weights v) (meshCenter N v)
      m z (fun i t => P t i) φ (F.k.m (r v)) R B := by
  have hh : 0 ≤ H := by linarith
  have hT₀ := cal.2.2.2.1
  have f := site.finite hg hc hh hT₀ hv hs hctrl
  have q := (f.bounds hh hv.1 hT₀ hs).2.1
  intro v
  obtain ⟨R,hR⟩ := receiving_balance f hh hT₀ hv.1 hs hT (r v)
  refine ⟨R,cellBirth F T (r v),hz,hm,hg,cal.1,cal.2.2.1,hH,f.plan.small.1,
    f.plan.small.2.trans (by norm_num),hw,meshCenter_mem g.mesh v,f.plan.kernel,hR,?_⟩
  intro j hj hj'
  obtain ⟨l,hl,i,hi,hflag,hp,h₀,hit,hl₀,hi₀⟩ := hmark v j hj hj'
  refine ⟨F.a.X l,F.a.m l,F.d.m i,?_,hl₀,hi₀⟩
  rw [show (fun t => P t j) = F.d.X i from (funext hp).symm]
  have fly := obtain_flights (l := l) f ha hd h₀
  refine ⟨fly,through_unique fly hit,target_lower f site hh hT₀ zero_le_one l hl,
    principal_lower f site hh hT₀ hv.1 hs hK i,?_,
    assigned_source hg hc cal hh hv.1 ⟨hv.1.le,by linarith [hv.2]⟩ hs f g he v l i hi hflag⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((F.d.running (right_mem_Icc.mpr hh) i).2 t ht).trans
    ((Finset.single_le_sum (f := fun j => runningMass (F.d.m j) H)
      (fun j _ => (F.d.running (right_mem_Icc.mpr hh) j).1) (Finset.mem_univ i)).trans
        (q.td.trans (by linarith [hv.2])))



set_option maxHeartbeats 520000 in
theorem fixed_cells (hg : 1 < γ) (hH : 2048 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n m : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ} {φ : ℝ → ℝ}
      {r : Fin (10*N) ≃ ν} {y : ν → ℝ} {J : Finset (Fin L)} {M : Schedule H N S J}
      {D : Fin L → κ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {weights : Fin (10*N) → ℝ} {b σ : ℝ},
      0 < b → b ≤ ε → Fixed γ (4*b) F H₀ φ r S y J M D →
      F.Observables γ → bandsMass F.a F.d F.k H ≤ 8*b →
      (∀ s l, |F.v s (la l)-1| ≤ 1/4) → (∀ s i, |F.v s (ld i)+1| ≤ 1/4) →
      (∀ v, y (r v) = meshCenter N v) →
      Glass.Reverse12.Schedule z → 0 < m → meshWidth 0 N ≤ 1/(m:ℝ) →
      Marked F J S D m z P weights b σ →
      ∀ v, ∃ R B : ℝ → ℝ, CellRun γ (stateMatrix γ (reference γ) 0 0) A 1 H
        (meshWidth 0 N) b σ (∑ i, weights i) (weights v) (meshCenter N v)
        m z (fun i t => P t i) φ (F.k.m (r v)) R B := by
  have hh : 0 ≤ H := by linarith
  have h₀ : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  obtain ⟨δ,A,T,cal⟩ := calibration hg h₀
  obtain ⟨η,hη,hu⟩ := uniform_columns hg (show reference γ 1 = 0 from rfl) hh
  have hδ := cal.2.1
  have hA := cal.2.2.1
  have hT := cal.2.2.2.1
  let Q := spendCoeff (stateMatrix γ (reference γ) 0 0) T
  let B := 2*T/(stateMatrix γ (reference γ) 0 0)
  have hQ : 0 < Q := by unfold Q spendCoeff; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min (min (η/4) (δ/8)) (min (1/96) (min (1/(192*Q))
    (min (1/(32*B)) (1/(1152*T))))),A,by positivity,hA,?_⟩
  intro κ ν _ _ L N n m F S φ r y J M D z P weights b σ hb hb' g ho hbnd ha hd hcenters
    hz hm hw hmark
  simp only [le_min_iff] at hb'
  have h₁ : 24*Q*(4*b) < 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 192*Q)).mp hb'.2.2.1]
  have h₂ : 8*B*(4*b) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 32*B)).mp hb'.2.2.2.1]
  have h₃ : 8*(36*T)*(4*b) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 1152*T)).mp hb'.2.2.2.2]
  have hV : 0 < 4*b := by positivity
  have hδ' : 2*(4*b) ≤ δ := by linarith only [hb'.1.2]
  have hvc : UniformColumns γ H (4*b) (reference γ) :=
    hu (4*b) ⟨hV.le,by linarith only [hb'.1.1]⟩
  have hmass : bandsMass F.a F.d F.k H ≤ 2*(4*b) := by linarith only [hbnd]
  have hv (s) (_ : s ∈ Ico 0 H) (l) : F.v s (la l) ∈ Icc (1/2:ℝ) (3/2) := by
    constructor <;> linarith only [abs_le.mp (ha s l)]
  have hi (s) (_ : s ∈ Ico 0 H) (i) : F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2) := by
    constructor <;> linarith only [abs_le.mp (hd s i)]
  have ht := (g.update hg hh hc cal ho hV hvc hδ' hmass hv hi).table hc hh
  have hsite := ht.sites hc hcenters
  refine cell_actual hg hH hc cal ⟨hV,by linarith only [hb'.2.1]⟩ h₁ h₂ h₃ g hsite
    ?_ hvc ha hd hz hm hw hmark
  intro s hs
  have he := right_mem_Icc.mpr hh
  have hctrl := hvc he (g.motion.preliminary he hV hmass)
  have h := Ico_subset_Icc_self hs
  have hm' := (bandsMass_mono F.a F.d F.k h he h.2).trans hmass
  obtain ⟨hla,hld⟩ := g.motion.fields h hm'
  exact ⟨(hctrl s h).1,(hctrl s h).2,hm',
    fun l => ⟨by rw [abs_of_nonneg (hla l).1]; exact (hla l).2.trans hδ',
      (g.motion.left s h l).2⟩,
    fun i => ⟨by rw [abs_of_nonneg (hld i).1]; exact (hld i).2.trans hδ',
      (g.motion.right s h i).2⟩,
    g.motion.fixed s h,hv s hs,hi s hs⟩

end Glass.Reverse12.Weighted.RateMap
