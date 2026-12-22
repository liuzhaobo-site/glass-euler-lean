import Paper.Sections.TrialBracketsFlow
import Paper.Sections.BalanceSmooth
import Paper.Sections.FieldContinuous
import Paper.Sections.LaunchRows
import Paper.Sections.WaveSplit
import Paper.Sections.WaveShared

/-! §7.3. Translation and the three oriented conjugated brackets on
a trial, with the masses clipped as in §7.4. No fixed point or residual
bound enters this identity. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Matrix.Norms.Operator Classical Topology ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H b c : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ} {H₀ φ : ℝ → ℝ} {p : State}
    {y : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ}

theorem trial_smooth_labels (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {y : ν → ℝ} {J : Finset (Fin L)}
      {O : Finset κ} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b →
      MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y →
      F.a.SmoothLabels ∧ F.d.SmoothLabels ∧ F.k.SmoothLabels := by
  obtain ⟨η,B,hη,hB,hu⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨min 1 (η/11),by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n F y J O φ hv hp
  obtain ⟨hb₁,hη'⟩ := le_min_iff.mp hb.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have ht := (hu (11*b) ⟨mul_nonneg (by norm_num) hb.1.le,by linarith⟩
    hv.motion hd hv.eq h₀).1
  obtain ⟨C,ha,hd,hk⟩ := ht.mass_lipschitz hH (Real.exp_pos _) hB.le
  exact ⟨F.a.smooth_of_shape ha hp.kernel (w := (meshWidth 0 N)^5) (fun l => (hp.left l).2),
    F.d.smooth_of_shape hd hp.kernel (w := (meshWidth 0 N)^5) (fun i => (hp.right i).2),
    F.k.smooth_of_shape hk hp.kernel (w := 2*meshWidth 0 N) (fun r => (hp.stationary r).2.1)⟩

theorem trial_field_regular (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀)
    (hv : F.Valid γ p c b)
    (hp : MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y)
    (hr : MeshGenerators γ F H₀ S) (hf : ∀ᵐ t ∂dx H, CenterFlow F t) :
    ∀ᵐ t ∂dx H, Continuous (matrixTime (runR F) t) ∧ Continuous (matrixSpace (runPhi F) t) ∧
      ∀ x, DifferentiableAt ℝ (fun s => runR F s x) t ∧ DifferentiableAt ℝ (runPhi F t) x := by
  have ht' : ∀ᵐ t ∂dx H, t ∈ Ioo 0 H := ae_restrict_mem measurableSet_Ioo
  filter_upwards [trial_field_evolution hg hH hc hv hp hr hf,ht'] with t he ht
  have hs (e : Labels (Fin L) κ ν) : ContDiff ℝ ∞ (bandsQ F.a F.d F.k t e) := by
    rcases e with (l|i)|r
    · change ContDiff ℝ ∞ (fun x => F.a.m l t * F.a.φ l (x-F.a.X l t))
      rw [(hp.left l).2]
      exact contDiff_const.mul ((leafShape_smooth hp.kernel _).comp (contDiff_id.sub contDiff_const))
    · change ContDiff ℝ ∞ (fun x => F.d.m i t * F.d.φ i (x-F.d.X i t))
      rw [(hp.right i).2]
      exact contDiff_const.mul ((leafShape_smooth hp.kernel _).comp (contDiff_id.sub contDiff_const))
    · change ContDiff ℝ ∞ (fun x => F.k.m r t * F.k.φ r (x-F.k.X r t))
      rw [(hp.stationary r).2.1]
      exact contDiff_const.mul ((leafShape_smooth hp.kernel _).comp (contDiff_id.sub contDiff_const))
  have sm : ContDiff ℝ ∞ (runPhi F t) :=
    ContDiff.sum (fun e _ => (contDiff_const.mul (hs e)).smul contDiff_const)
  have hΦ : Continuous (matrixSpace (runPhi F) t) := sm.continuous_deriv (by simp)
  have hD : Continuous (fun x => (∑ e, deriv (labelMass F e) t • baseDensity γ F H₀ S t e x) +
      ∑ l, F.a.labelDensity t x l • cutSlope γ F.a H₀ (meshWidth 0 N) t l) := by
    apply Continuous.add
    · exact continuous_finsetSum _ fun e _ =>
        (baseDensity_continuous γ F H₀ S t e).const_smul (deriv (labelMass F e) t)
    · exact continuous_finsetSum _ fun l _ =>
        (F.a.label_spec (Ioo_subset_Icc_self ht) l).1.smul continuous_const
  exact ⟨(hD.sub hΦ).congr fun x => (eq_sub_of_add_eq (he.2 x).2.2).symm,
    hΦ,fun x => ⟨(he.2 x).1,(he.2 x).2.1⟩⟩

/-- §7.3, after (7.5). The differential identity holds simultaneously
for all spatial points on a full-measure set of times. The three
same-family assertions and the bracket expansion hold at every time.
Here runMixSum sums runMixB in the order ad, ak, kd. -/
theorem brackets (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop, ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) ≃ ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O S : Finset κ} {φ : ℝ → ℝ},
      F.Valid γ (reference γ) c b → F.Seeded J z tag →
      (↥J ≃ Fin (10*N) × Fin ⌈H/meshWidth 0 N⌉₊) →
      MeshSchedule J tag W F r i y O S φ → MeshRows γ F H₀ r tag i S →
      Monotone (fun l => F.a.X l 0) → MeshGenerators γ F H₀ S →
      PrincipalMotion γ F S → WaveMotion γ F H₀ → LaunchRows γ F H₀ S →
      (∀ᵐ t ∂dx H, CenterFlow F t) →
      (∀ᵐ t ∂dx H, (∀ e, DifferentiableAt ℝ (labelMass F e) t) ∧
        ∀ x, DifferentiableAt ℝ (fun s => runR F s x) t ∧ DifferentiableAt ℝ (runPhi F t) x ∧
        matrixTime (runR F) t x + matrixSpace (runPhi F) t x =
          (∑ e, deriv (labelMass F e) t • baseDensity γ F H₀ S t e x) +
          ∑ l, F.a.labelDensity t x l • cutSlope γ F.a H₀ (meshWidth 0 N) t l) ∧
      (∀ t ∈ Icc 0 H, ∀ x : ℝ,
        (∀ l j, F.a.labelDensity t x l * F.a.labelDensity t x j ≠ 0 →
          F.R t (la l) = F.R t (la j)) ∧
        (∀ u v, F.d.labelDensity t x u * F.d.labelDensity t x v ≠ 0 →
          F.R t (ld u) = F.R t (ld v)) ∧
        (∀ u v, F.v t (lk u) = F.v t (lk v)) ∧
        (let Z := trialZ γ F.U t x
         Z * gasBracket (runR F t x) (runPhi F t x) * Z⁻¹ = -runMixSum γ F t x)) ∧
      (let a := gasGenerator γ 1 0 (-1)
       let k := gasGenerator γ 0 (-1) 0
       let d := gasGenerator γ (-1) 0 (-1)
       gasBracket a d = gasGenerator γ 0 0 (-2 * alpha γ) ∧
       gasBracket a k = gasGenerator γ 0 0 (-beta γ) ∧
       gasBracket k d = gasGenerator γ 0 0 (beta γ)) := by
  obtain ⟨α,hα,ha⟩ := wave_split hg hH hc
  obtain ⟨β,hβ,hd⟩ := launch_rows hg hH hc
  obtain ⟨δ,hδ,hs⟩ := principal_separation hg hH
  refine ⟨min α (min β δ),by positivity,?_⟩
  intro b hb c hc' n
  obtain ⟨hba,hbd⟩ := le_min_iff.mp hb.2
  obtain ⟨hbl,hbs⟩ := le_min_iff.mp hbd
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hlim : Tendsto (fun N : ℕ => H*√(meshWidth 0 N)) atTop (𝓝 0) := by
    simpa using hw.sqrt.const_mul H
  filter_upwards [ha b ⟨hb.1,hba⟩ c hc',hd b ⟨hb.1,hbl⟩ c hc' n,
    wave_shared hH hc n,eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N h₁ h₂ h₃ hN hT
  intro κ ν _ _ L J tag F W z r i y O S φ hv hseed e hm hu ho hr hp hwm hl hf
  have hsh := h₃ hseed e ho hwm hf
  have hleft := fun l => (hm.mesh.left l).2
  have hsplit := (h₁ hv hm.mesh.kernel hleft hsh hwm hf).2
  have he : MeshGaps F H₀ S := ⟨hsplit,(h₂ hv hm hu hp hf hl).1⟩
  have hsep := hs b ⟨hb.1,hbs⟩ c hc' hv (hu.allPass hc hN hm) hm.table hm.cover hm.unique hp
  have hi := hm.table.starts_subtype hm.cover hm.unique
  refine ⟨trial_field_evolution hg hH hc hv hm.mesh hr hf,?_,mixing_basic γ⟩
  intro t ht x
  have hA (l j) (hq : F.a.labelDensity t x l * F.a.labelDensity t x j ≠ 0) :
      F.R t (la l) = F.R t (la j) := by
    rw [hr.left t ht l,hr.left t ht j,
      hsh.blend_overlap hc hm.mesh.small hT.le hm.mesh.kernel hleft ht (he.split t ht) hq]
  have hD (u v) (hq : F.d.labelDensity t x u * F.d.labelDensity t x v ≠ 0) :
      F.R t (ld u) = F.R t (ld v) := by
    rcases he.right_overlap hm.mesh.small ht hm.mesh.kernel (fun l => (hm.mesh.right l).2)
      hi (hsep t ht) hq with rfl|⟨hu',hv'⟩
    · rfl
    rw [hr.right t ht u,hr.right t ht v,ite_eq_right hu',ite_eq_right hv']
  exact ⟨hA,hD,fun u v => (hv.motion.fixed t ht u).2.trans (hv.motion.fixed t ht v).2.symm,
    run_mixing hv ht x (fun l j h => Or.inr (hA l j h)) (fun u v h => Or.inr (hD u v h))⟩

end Glass
