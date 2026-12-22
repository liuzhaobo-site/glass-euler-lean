import Paper.Sections.FieldEvolution

/-! §7.3. Trial masses are the positive parts of the signed balances.
Before imposing the fixed point, their derivatives can differ from the
allocation rates. Both acoustic families use the blended chain rule,
with a constant masked diagonal for the d labels. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H b c t : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ} {H₀ φ : ℝ → ℝ} {p : State}
    {y : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ}

/-- Differentiability after clipping, including charged compensators. -/
theorem TrialBand.clipped_diff {ι : Type} [Fintype ι] {j : SpeedBand}
    {a : TrialBand ι j H} {r : ι → ℝ → ℝ} (hh : 0 ≤ H) (hb : a.Balances r) :
    ∀ᵐ t ∂dx H, ∀ i, DifferentiableAt ℝ (a.m i) t := by
  apply ae_all_iff.mpr
  intro i
  obtain ⟨ha,_,he,_⟩ := a.signed_balance hb hh i
  have h := (LipschitzWith.id.max_const (0:ℝ)).comp_absolutelyContinuousOnInterval ha
  unfold dx
  filter_upwards [ae_restrict_of_ae h.ae_differentiableAt,
    ae_restrict_mem measurableSet_Ioo] with t hd ht
  rw [uIcc_of_le hh] at hd
  apply (hd (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact he s hs

def labelMass (F : MeshRun (Fin L) κ ν N n H) : Labels (Fin L) κ ν → ℝ → ℝ :=
  Sum.elim (Sum.elim F.a.m F.d.m) F.k.m

private theorem moving_evolution {ι : Type} [Fintype ι] {j : SpeedBand}
    (a : TrialBand ι j H) (R : ℝ → ι → GasMatrix) (v : ℝ → ι → ℝ)
    (hg : 1 < γ) (ε x : ℝ) (p : ℝ → ι → ι → ℝ) (ht : t ∈ Ioo 0 H)
    (hm : ∀ i, DifferentiableAt ℝ (a.m i) t)
    (hv : ∀ i, HasDerivAt (a.X i) (v t i) t)
    (hφ : ∀ i, Differentiable ℝ (a.φ i))
    (hp : ∀ i k, DifferentiableAt ℝ (fun s => p s i k) t)
    (hR : ∀ s ∈ Icc 0 H, ∀ i, R s i =
      shockField γ ε (blendMass (p s) (fun l => a.m l s) i)) :
    let A := fun s => mixR (a.labelDensity s x) (R s)
    let B := fun y => mixPhi (a.labelDensity t y) (v t) (R t)
    DifferentiableAt ℝ A t ∧ DifferentiableAt ℝ B x ∧
      deriv A t + deriv B x =
        (∑ i, deriv (a.m i) t • blendColumn γ ε (p t)
          (fun l z => a.φ l (z-a.X l t)) (fun l => a.m l t) i x) +
        ∑ i, a.labelDensity t x i •
          deriv (fun s => shockField γ ε (blendMass (p s) (fun l => a.m l t) i)) t := by
  intro A B
  let G := fun s i => shockField γ ε (blendMass (p s) (fun l => a.m l s) i)
  have he : A =ᶠ[𝓝 t] (fun s => mixR (a.labelDensity s x) (G s)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact congrArg (mixR (a.labelDensity s x)) (funext (hR s hs))
  have hb : B = fun y => mixPhi (a.labelDensity t y) (v t) (G t) := by
    funext y
    exact congrArg (mixPhi (a.labelDensity t y) (v t)) (funext (hR t (Ioo_subset_Icc_self ht)))
  obtain ⟨h₁,h₂,h₃⟩ := blend_evolution (x := x) (φ := a.φ) hg ε
    (fun i => (hm i).hasDerivAt) hv (fun i => hφ i _) hp
  rw [hb,he.deriv_eq]
  exact ⟨h₁.congr_of_eventuallyEq he,h₂,h₃⟩

private def dMask (S : Finset κ) (i j : κ) : ℝ :=
  if i = j then (if i ∈ S then 1 else 0) else 0

private theorem dMask_mass (S : Finset κ) (m : κ → ℝ) (i : κ) :
    blendMass (dMask S) m i = if i ∈ S then m i else 0 := by
  simp [blendMass,dMask,ite_mul]

omit [Fintype ν] in
private theorem dMask_column (hg : 1 < γ) (i : κ) (x : ℝ) :
    blendColumn γ 1 (dMask S) (fun l z => F.d.φ l (z-F.d.X l t))
      (fun l => F.d.m l t) i x = baseDensity γ F H₀ S t (ld i) x := by
  by_cases hi : i ∈ S <;>
    simp [baseDensity,ld,hi,blendColumn,dMask,blendMass,ite_mul,mul_ite,
      ite_smul,shockField_zero hg]

/-- Translation cancels for the actual (possibly clipped) masses,
without imposing a fixed point or a sign for the signed balances. -/
theorem trial_field_evolution (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀)
    (hv : F.Valid γ p c b)
    (hp : MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y)
    (hr : MeshGenerators γ F H₀ S) (hf : ∀ᵐ t ∂dx H, CenterFlow F t) :
    ∀ᵐ t ∂dx H, (∀ e, DifferentiableAt ℝ (labelMass F e) t) ∧
    ∀ x, DifferentiableAt ℝ (fun s => runR F s x) t ∧ DifferentiableAt ℝ (runPhi F t) x ∧
    matrixTime (runR F) t x + matrixSpace (runPhi F) t x =
      (∑ e, deriv (labelMass F e) t • baseDensity γ F H₀ S t e x) +
      ∑ l, F.a.labelDensity t x l • cutSlope γ F.a H₀ (meshWidth 0 N) t l := by
  have ha := TrialBand.clipped_diff hH hv.ba
  have hd := TrialBand.clipped_diff hH hv.bd
  have hk := TrialBand.clipped_diff hH hv.bk
  have ht' : ∀ᵐ t ∂dx H, t ∈ Ioo 0 H := ae_restrict_mem measurableSet_Ioo
  filter_upwards [ha,hd,hk,hf,ht'] with t hma hmd hmk hflow ht
  constructor
  · rintro ((l|i)|r)
    · exact hma l
    · exact hmd i
    · exact hmk r
  intro x
  have hm := Ioo_subset_Icc_self ht
  have hφ := (leafShape_smooth hp.kernel ((meshWidth 0 N)^5)).differentiable (by simp)
  obtain ⟨ha,ha',ea⟩ := moving_evolution F.a (fun s i => F.R s (la i))
    (fun s i => F.v s (la i)) hg (-1) x
    (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0)) ht hma hflow.1
    (fun i => (hp.left i).2.symm ▸ hφ)
    (fun i j => (groupWeight_smooth hc _ _ i j).differentiable (by simp) _) hr.left
  obtain ⟨hd,hd',ed⟩ := moving_evolution F.d (fun s i => F.R s (ld i))
    (fun s i => F.v s (ld i)) hg 1 x (fun _ => dMask S) ht hmd hflow.2
    (fun i => (hp.right i).2.symm ▸ hφ) (fun _ _ => differentiableAt_const _)
    (fun s hs i => by rw [dMask_mass]; exact hr.right s hs i)
  simp only [deriv_const',smul_zero,Finset.sum_const_zero,add_zero,
    dMask_column (F := F) (H₀ := H₀) (t := t) hg] at ed

  let A := fun s => mixR (F.k.labelDensity s x) (fun i => F.R s (lk i))
  let B := fun z => mixPhi (F.k.labelDensity t z) (fun i => F.v t (lk i)) (fun i => F.R t (lk i))
  have hA : HasDerivAt A (∑ i, deriv (F.k.m i) t • baseDensity γ F H₀ S t (lk i) x) t := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
    change HasDerivAt (fun s => F.k.labelDensity s x i • F.R s (lk i))
      (deriv (F.k.m i) t • (F.k.φ i (x-F.k.X i t) • gasGenerator γ 0 (-1) 0)) t
    rw [(hp.stationary i).2.2 t hm,smul_smul]
    refine ((((hmk i).hasDerivAt).mul_const (F.k.φ i (x-y i))).smul_const
      (gasGenerator γ 0 (-1) 0)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simp only [TrialBand.labelDensity,(hp.stationary i).2.2 s hs,(hv.motion.fixed s hs i).1]
  have he : B = fun _ => 0 := by
    funext z
    simp [B,mixPhi,fun i => (hv.motion.fixed t hm i).2]
  have hB : HasDerivAt B 0 x := he.symm ▸ hasDerivAt_const x (0 : GasMatrix)
  have hR := (ha.hasDerivAt.add hd.hasDerivAt).add hA
  have hΦ := (ha'.hasDerivAt.add hd'.hasDerivAt).add hB
  unfold matrixTime matrixSpace
  rw [show runPhi F t = fun z => mixPhi (fun e => bandsQ F.a F.d F.k t e z) (F.v t) (F.R t)
    from rfl]
  simp only [runR,mixR,mixPhi,Fintype.sum_sum_type]
  refine ⟨hR.differentiableAt,hΦ.differentiableAt,?_⟩
  refine (congrArg₂ (· + ·) hR.deriv hΦ.deriv).trans ?_
  rw [add_add_add_comm]
  conv_lhs => lhs; rw [add_add_add_comm]
  simp only [la,ld,lk] at ea ed ⊢
  rw [ea,ed,add_zero]
  conv_lhs => lhs; rw [add_right_comm]
  rw [add_right_comm]
  rfl

end Glass
