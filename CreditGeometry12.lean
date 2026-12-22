import AdUpper12
import GroupedTail12
import ActiveRows12

/-! A nonzero contact entry localizes both of its inputs, and every
member of the left input's positive class, at its receiving centre. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T K b σ C t x w a δ : ℝ} {L N n m : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {H₀ φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {hm : 0 < m}
    {S : Finset κ} {J : Finset (Fin L)} {M : Schedule H N S J}
    {r : Fin (10*N) ≃ ν} {D : Fin L → κ → ℝ} {y : ν → ℝ}
    {Q : JointBook (Fin L) κ ν} {Tad : Fin L → κ → GasMatrix}
    {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {B : Fin L → ℝ} {bad : Fin L → Finset (Fin L)}

private theorem near_shape {ι : Type} {j : SpeedBand} (A : TrialBand ι j H)
    (hφ : IsLeafKernel φ) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (l : ι) (h : A.φ l = leafShape φ (w^5))
    (hp : 0 < A.labelDensity t x l) : |x-A.X l t| ≤ w := by
  by_contra! he
  have hh := pow_le_pow_of_le_one hw.1.le (by linarith [hw.2] : w ≤ 1) (by decide : 1 ≤ (5:ℕ))
  rw [pow_one] at hh
  rw [TrialBand.labelDensity,h,leafShape_zero hφ (pow_pos hw.1 5) (hh.trans he.le),mul_zero] at hp
  exact lt_irrefl _ hp

set_option maxHeartbeats 320000 in
theorem credit_near (ht : t ∈ Icc 0 H)
    (shape : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (he : ∀ j, y (r j) = meshCenter N j)
    (hr : Q.JointRules (stateMatrix γ (reference γ) 0 0) T (F.a.labelDensity t x)
      (F.d.labelDensity t x) (F.k.labelDensity t x) (meshColumns γ F H₀ S t) Tad Tak Tkd)
    (mask : Mask H t x Q r Tad) {l i} (hn : Q.yad l i ≠ 0) :
    |F.a.X l t-y Q.dest| ≤ 3*meshWidth 0 N/2 ∧ |F.d.X i t-y Q.dest| ≤ 2*meshWidth 0 N := by
  have hi : InGate H t x := by
    by_contra h
    apply hn
    rw [(mask.off h).2.2.2.1]
    rfl
  have h₀ := (meshCenter_half N (r.symm Q.dest)).mp (mask.cell hi)
  rw [← he,r.apply_symm_apply] at h₀
  obtain ⟨ha,hd⟩ := (hr.ad l i).inputs_pos (Or.inl rfl)
    (F.a.density_pos ht x l) (F.d.density_pos ht x i) (Or.inr hn)
  have h₁ := near_shape F.a shape.kernel shape.small l (shape.left l).2 ha
  have h₂ := near_shape F.d shape.kernel shape.small i (shape.right i).2 hd
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,shape.small.1]

set_option maxHeartbeats 280000 in
theorem credit_group (hc : IsCutProfile H₀) (hw : 0 < w) (ht : t ∈ Icc 0 H)
    {A : TrialBand (Fin L) .a H} (hs : SharedSpeed A H₀ w) (hB : ∀ l, 0 ≤ B l)
    (hd : 0 ≤ δ) (hbad : ∀ j, (bad j).card ≤ m)
    (hpay : ∀ l u, |A.X l t-u| ≤ 2*w → ∀ j, grouped A H₀ w t j l →
      missed B bad δ A (gridFactor hm z P u t) t l j)
    {j u} (h : |A.X j t-u| ≤ 3*w/2) :
    gridFactor hm z P u t * groupMass A H₀ w t j ≤ (∑ i, B i) + (m:ℝ)^8*m*δ := by
  let I := Finset.univ.filter fun l => 0 < groupWeight H₀ w (fun i => A.X i 0) t j l
  have he : groupMass A H₀ w t j = ∑ i ∈ I, A.m i t := by
    unfold groupMass activeMass I
    rw [Finset.sum_filter]
  rw [he]
  refine group_budget I (bad j) B (fun i => A.m i t) hB (theta_weight hm z u) hd (hbad j) ?_
  intro l hl
  have hp := (Finset.mem_filter.mp hl).2
  have hx := A.group_distance hc hw ht hs.1 hs.2.1 hp (hs.2.2 j l)
  exact hpay l u (by linarith only [hx,h,hw,abs_sub_le (A.X l t) (A.X j t) u]) j hp

end Glass.Reverse12.Weighted.RateMap
