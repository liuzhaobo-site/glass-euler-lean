import Paper.Sections.CompatibilityBudget
import Paper.Sections.OrdinaryInterval
import Paper.Sections.SpatialComparison
import Paper.Sections.WeightedTube

/-! §9.3. Ordinary d labels. Exclude the principal densities throughout a
four-radius interval, and estimate the two other families on a wider tube. -/
noncomputable section
open MeasureTheory Filter Set Real Function
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V B C K t x : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {F : MeshRun (Fin L) κ ν N n H} {H₀ φ : ℝ → ℝ} {S O : Finset κ}
    {J : Finset (Fin L)} {y : ν → ℝ} {p : State}

/-- S labels the principal waves. Its complement includes dormant launches. -/
def OrdinaryWindow (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) (C V : ℝ) : Prop :=
  ∀ t ∈ Icc 0 H, ∀ a : ℝ,
    (∫ z in Icc a (a+4*(meshWidth 0 N)^5), ∑ i ∈ Sᶜ, F.d.labelDensity t z i) ≤
      C * √(meshWidth 0 N) * V^2

def ordinaryDisplacement (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H)
    (S : Finset κ) (t x : ℝ) :=
  ∑ i ∈ Sᶜ, F.d.labelDensity t x i *
    ‖trialZ γ F.U t x - trialZ γ F.U t (F.d.X i t)‖

def tubeMass {ι : Type} [Fintype ι] {j : SpeedBand} (G : TrialBand ι j H)
    (w t x : ℝ) :=
  ∫ z in Ioc (x-w) (x+w), bandDensity G.X G.m G.φ t z

omit [Fintype ν] in
theorem MeshGaps.ordinary_window (hg : MeshGaps F H₀ S)
    (hp : MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N))
    (hc : OrdinaryWindow F S C V) (ht : t ∈ Icc 0 H)
    {i : κ} (hi : i ∉ S) (hq : F.d.labelDensity t x i ≠ 0) :
    let w := meshWidth 0 N
    uIoc (F.d.X i t) x ⊆ Ioc (x-w) (x+w) ∧
    (∫ z in uIoc (F.d.X i t) x, bandDensity F.d.X F.d.m F.d.φ t z) ≤ C * √w * V^2 := by
  intro w
  have hw : 0 < w := hp.small.1
  have hs : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hp.small.2 4) hw.le
  have hd (j : κ) (z : ℝ) (h : F.d.labelDensity t z j ≠ 0) :
      |z-F.d.X j t| < w^5 := by
    by_contra! h'
    apply h
    rw [TrialBand.labelDensity,(hp.right j).2,leafShape_zero hp.kernel (pow_pos hw 5) h',mul_zero]
  obtain ⟨hl,hr⟩ := abs_lt.mp (hd i x hq)
  have hmi := lt_of_le_of_ne (F.d.pos i t ht) (Ne.symm (left_ne_zero_of_mul hq))
  let a := x-2*w^5
  have hpos : 0 < w^5 := pow_pos hw _
  have hu : uIoc (F.d.X i t) x ⊆ Icc a (a+4*w^5) := by
    apply uIoc_subset_uIcc.trans
    apply Icc_subset_Icc
    · exact le_min (by unfold a; linarith) (by unfold a; linarith)
    · exact max_le (by unfold a; linarith) (by unfold a; linarith)
  refine ⟨Ioc_subset_Ioc (le_min (by linarith) (by linarith))
    (max_le (by linarith) (by linarith)),?_⟩
  refine (setIntegral_mono_set (F.d.density_total ht).1.integrableOn
    (Eventually.of_forall (F.d.density_nonneg t ht)) hu.eventuallySubset).trans ?_
  refine le_trans (le_of_eq ?_) (hc t ht a)
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  symm
  apply Finset.sum_subset (Finset.subset_univ Sᶜ)
  intro j _ hj
  have hj' : j ∈ S := by simpa using hj
  by_contra h
  obtain ⟨hl',hr'⟩ := abs_lt.mp (hd j z h)
  have hnear : |F.d.X i t - (F.d.X j t - w^5)| ≤ 5*w^5 := by
    unfold a at hz
    rw [abs_le]
    constructor <;> linarith only [hl,hr,hl',hr',hz.1,hz.2,hpos]
  have hfar : (w-w^5)/2 ≤ _ := hg.launch t ht i hi hmi j hj'
  linarith only [hw,hs,hnear,hfar]

theorem ordinary_motion_bound (hg : MeshGaps F H₀ S)
    (hp : MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N))
    (hc : OrdinaryWindow F S C V)
    (hm : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R)
    (ht : t ∈ Icc 0 H) (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hz : ∀ z, ‖trialZ γ F.U t z‖ ≤ B) (hr : ∀ e, ‖F.R t e‖ ≤ K) (x : ℝ) :
    let w := meshWidth 0 N
    let Q := bandDensity F.d.X F.d.m F.d.φ t x
    ordinaryDisplacement γ F S t x ≤ B*K *
      (Q*tubeMass F.a w t x + Q*tubeMass F.k w t x + Q*(C*√w*V^2)) := by
  intro w Q
  let D := tubeMass F.a w t x + tubeMass F.k w t x + C*√w*V^2
  have hd : 0 ≤ D := add_nonneg (add_nonneg
    (integral_nonneg (F.a.density_nonneg t ht))
    (integral_nonneg (F.k.density_nonneg t ht))) (by positivity)
  have hsum (z : ℝ) : (∑ e, bandsQ F.a F.d F.k t e z) =
      bandDensity F.a.X F.a.m F.a.φ t z + bandDensity F.d.X F.d.m F.d.φ t z +
      bandDensity F.k.X F.k.m F.k.φ t z := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
  calc
    _ ≤ ∑ i ∈ Sᶜ, F.d.labelDensity t x i * (B*K*D) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hq : F.d.labelDensity t x i = 0
      · simp [hq]
      apply mul_le_mul_of_nonneg_left _ (F.d.density_pos ht x i)
      have hx := spatial_comparison_center (a:=F.d.X i t) (x:=x) (Z:=trialZ γ F.U t)
        (bandsQ F.a F.d F.k t) (F.R t) (fun e => (bandsQ_spec F.a F.d F.k ht e).1)
        (fun e => (bandsQ_spec F.a F.d F.k ht e).2.1) hr (hm.spatial t ht) (fun z _ => hz z)
      apply hx.trans
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hK)
      obtain ⟨hu,hδ⟩ := hg.ordinary_window hp hc ht (Finset.mem_compl.mp hi) hq
      have ha := (F.a.density_total ht).1
      have hi' := (F.d.density_total ht).1
      have hk := (F.k.density_total ht).1
      simp_rw [hsum]
      rw [integral_add (f := fun y => bandDensity F.a.X F.a.m F.a.φ t y +
        bandDensity F.d.X F.d.m F.d.φ t y) (ha.add hi').integrableOn hk.integrableOn,
        integral_add ha.integrableOn hi'.integrableOn]
      unfold D tubeMass
      rw [add_right_comm]
      exact add_le_add (add_le_add
        (setIntegral_mono_set ha.integrableOn (Eventually.of_forall
          (F.a.density_nonneg t ht)) hu.eventuallySubset)
        (setIntegral_mono_set hk.integrableOn (Eventually.of_forall
          (F.k.density_nonneg t ht)) hu.eventuallySubset)) hδ
    _ ≤ ∑ i, F.d.labelDensity t x i * (B*K*D) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (F.d.density_pos ht x i) (by positivity))
    _ = _ := by
      rw [← Finset.sum_mul]
      change Q * (B*K*D) = _
      unfold D
      ring

end Glass
