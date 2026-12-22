import Paper.Sections.MeshCeiling
import Paper.Sections.EarlyDynamics
import Paper.Sections.EarlyZero
import Paper.Sections.InitialState

/-! §8.5. Ordinary labels before the first principal d arrival. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}
variable {φ : ℝ → ℝ} {w u z s x C K D : ℝ} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}

namespace MeshPlan

theorem early_vanish (hm : MeshPlan a d k P c J O φ w) (hH : 512 ≤ H)
    (ht : BookTrial a d k P h B) (hh : 0 < h) (hB : 0 ≤ B) (he : ExactMass a d k P) :
    ∀ s ∈ Icc 0 32, (∀ i ∈ O, d.m i s = 0) ∧ ∀ r, k.m r s = 0 := by
  obtain ⟨A,hA,ha,hd⟩ := common_label_bound a d
  have hm' : (32:ℝ) ∈ Icc 0 H := ⟨by norm_num,by linarith⟩
  exact he.early_zero ht.bd ht.bk O hm.ordinary (fun r => (hm.stationary r).1) hm'
    (ht.early_rate hh hB O hA ha hd 32 hm'.2 (hm.early hH))

theorem far_left (hm : MeshPlan a d k P c J O φ w) (hH : 512 ≤ H)
    (ht : BookTrial a d k P h B) (hh : 0 < h) (hB : 0 ≤ B) (he : ExactMass a d k P)
    (l : ι) (hp : 0 < a.m l 0) (hf : a.m l 0 ≤ ∫ s in Icc (0:ℝ) H, debit P H l s) :
    a.X l 0 ≤ -12 := by
  have hz : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,by linarith⟩
  obtain ⟨s,hs,x,hr,hx⟩ := future_witness (hm.good ht) l hz (hp.trans_le hf)
  obtain ⟨hxx,_,r,_,hk,hshape,t,ht',hstep,hhit⟩ := hm.charge hr hs l hx
  have hlate : 32 < s := by
    by_contra! h
    have hn := (hm.early_vanish hH ht hh hB he s ⟨hs.1,h⟩).2 r
    exact (k.active r hs hk).1.ne' hn
  have hc := (charge_shift hm.small.1 hm.kernel (a.lip l) (hm.left l).1 hhit ht' hs
    hstep hshape (show |c r-c r| ≤ w by simpa using hm.small.1.le)).2.1
  have hs' := (acoustic_secants (a.lip l) (hm.left l).1 hz hs hs.1).1
  linarith [hm.small.2,hxx.2,Real.sqrt_nonneg w]

theorem initial_clear (hm : MeshPlan a d k P c J O φ w) (hH : 512 ≤ H)
    (ht : BookTrial a d k P h B) (hh : 0 < h) (hB : 0 ≤ B) (he : ExactMass a d k P)
    (hf : ∀ l ∈ J, ∀ t ∈ Icc 0 H, a.m l t ≤ ∫ s in Icc t H, debit P H l s) :
    ∀ x ∈ Icc (-1:ℝ) 2, (∀ l, a.labelDensity 0 x l = 0) ∧ ∀ i, d.labelDensity 0 x i = 0 := by
  intro x hx
  have hz : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,by linarith⟩
  obtain ⟨hd,ha⟩ := hm.early_inside hH (left_mem_Icc.mpr (by norm_num)) hx
  constructor
  · intro l
    by_cases hl : l ∈ J
    · refine le_antisymm (le_of_not_gt fun hp => ?_) (a.density_pos hz x l)
      obtain ⟨hp',hs⟩ := a.active l hz hp
      have hf' := hm.far_left hH ht hh hB he l hp' (hf l hl 0 hz)
      rw [(hm.left l).2] at hs
      refine hs (leafShape_zero hm.kernel (pow_pos hm.small.1 5) ?_)
      exact (pow_le_of_le_one hm.small.1.le (by linarith [hm.small.2]) (by decide)).trans
        (le_trans (by linarith [hm.small.2,hx.1] : w ≤ x-a.X l 0) (le_abs_self _))
    exact ha l hl
  intro i
  by_cases hi : i ∈ O
  · rw [TrialBand.labelDensity,hm.ordinary i hi,zero_mul]
  exact hd i hi

end MeshPlan
end Glass
