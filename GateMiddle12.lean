import TraceFixed12

noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}



/-- Passage of prescribed targets and principals through the central strip.
The compensating and ordinary labels are *not* constrained here. -/
def Middle (H : ℝ) (X : ℝ → ℝ) :=
  ∃ s ∈ Icc (H/4-2) (3*H/4+2), X s ∈ Icc (-2:ℝ) 3

theorem gate_step {u : ℝ} (hg : InGate H s x) (hs : s ∈ Ico u (u+w)) (hw : w ≤ 1/16) :
    u ∈ Icc (H/4-2) (3*H/4+2) := by
  have h := hg.gate
  have hx := hg.mesh.1
  constructor
  · linarith only [hx,h,neg_le_abs (s-H/2),hs.2,hw]
  · linarith only [hx,h,le_abs_self (s-H/2),hs.1]

private theorem sent {ι α : Type} [Fintype ι] [DecidableEq α] {p : ι → ℝ} {f : ι → α} {l : α}
    (h : sendSplit f p l ≠ 0) : ∃ j, f j = l := by
  by_contra! hn
  exact h (Finset.sum_eq_zero (fun j _ => by simp [atomSplit,hn j]))

section MiddleLaunch
variable (u : TableRun γ V T F H₀ φ r S y J M)
    (hc : IsCutProfile H₀) (hh : 0 ≤ H)
include u hc hh

theorem ordinary_middle {i : κ} (hi : i ∉ S) (hp : F.d.m i H ≠ 0) :
    Middle H (F.d.X i) := by
  by_contra hn
  have hw := mesh_width_pos 0 u.mesh
  have hm : ∀ᵐ s ∂volume.restrict (Icc 0 H), s ∈ Ioo 0 H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hrate : ∀ᵐ s ∂volume.restrict (Icc 0 H), spaceRate F.P (ld i) s ≤ 0 := by
    filter_upwards [u.weights,hm] with s hs ht
    apply integral_nonpos_of_ae
    obtain ⟨j,hj,_⟩ := launchTime_unique hw (Ioo_subset_Ico_self ht)
    filter_upwards [hs] with x hx
    obtain ⟨Q,Tad,Tak,Tkd,hr,hm,hd,hmask,_⟩ := hx
    rw [M.routing_step u.mesh H₀ F.d.X (z := (s,x)) (Ioo_subset_Ico_self ht) hj] at hd
    have hbirth : Q.birth i = 0 := by
      change Q.w i * issued Q = 0
      by_contra hp'
      have hf := hmask.active (Or.inl (right_ne_zero_of_mul hp'))
      obtain ⟨t,_,hstep,m,D,A,e,_,hs',_,hQ,_⟩ :=
        M.fromSites u.fine hj u.anchors hmask.active hd (Or.inl (right_ne_zero_of_mul hp'))
      have hw' := left_ne_zero_of_mul hp'
      rw [hQ] at hw'
      obtain ⟨l,rfl⟩ := sent hw'
      have hdist := abs_le.mp (hs' l).2.2
      have hw₁ := Real.sqrt_le_one.mpr (u.plan.small.2.trans (by norm_num : (1:ℝ)/16 ≤ 1))
      exact hn ⟨t,gate_step hf hstep u.plan.small.2,by
        constructor <;> linarith only [hdist,hw₁,hf.mesh.1,hf.mesh.2]⟩
    rw [hr,JointBook.right,hbirth,add_zero]
    have he : Q.JointRules (stateMatrix γ (reference γ) 0 0) T (F.a.labelDensity s x)
        (F.d.labelDensity s x) (F.k.labelDensity s x) (meshColumns γ F H₀ S s) Tad Tak Tkd :=
      ⟨M.pairedAt hc u.fine hj hd,hm.flag,hm.ad,hm.ak,hm.kd⟩
    have ht' := Ioo_subset_Icc_self ht
    exact pay_in_nonpos he (F.a.density_pos ht' x) (F.d.density_pos ht' x)
      (F.k.density_pos ht' x) i
  exact hp (by rw [u.bd.2 i H (right_mem_Icc.mpr hh),u.zero i hi,zero_add,
    Function.comp_apply,max_eq_right (integral_nonpos_of_ae hrate)])

omit hc in
theorem compensator_middle {l : Fin L} (hl : l ∈ J) (hp : F.a.m l 0 ≠ 0) :
    Middle H (F.a.X l) := by
  by_contra hn
  have hw := mesh_width_pos 0 u.mesh
  have hm : ∀ᵐ s ∂volume.restrict (Icc 0 H), s ∈ Ioo 0 H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hrate : ∀ᵐ s ∂volume.restrict (Icc 0 H), 0 ≤ spaceRate F.P (la l) s := by
    filter_upwards [u.weights,hm] with s hs ht
    apply integral_nonneg_of_ae
    obtain ⟨j,hj,_⟩ := launchTime_unique hw (Ioo_subset_Ico_self ht)
    filter_upwards [hs] with x hx
    obtain ⟨Q,Tad,Tak,Tkd,hr,hm,hd,hmask,_⟩ := hx
    rw [M.routing_step u.mesh H₀ F.d.X (z := (s,x)) (Ioo_subset_Ico_self ht) hj] at hd
    have hpay : Q.amount l = 0 := by
      by_contra hp'
      have hf := hmask.active (Or.inr ⟨l,hp'⟩)
      obtain ⟨t,_,hstep,m,D,A,e,_,hs',ha,_,hQ⟩ :=
        M.fromSites u.fine hj u.anchors hmask.active hd (Or.inr ⟨l,hp'⟩)
      have hw' : Q.u l ≠ 0 := left_ne_zero_of_mul hp'
      rw [hQ] at hw'
      obtain ⟨i,rfl⟩ := sent hw'
      have hdist := abs_le.mp (hs' i).2.2
      have hw₁ := Real.sqrt_le_one.mpr (u.plan.small.2.trans (by norm_num : (1:ℝ)/16 ≤ 1))
      exact hn ⟨t,gate_step hf hstep u.plan.small.2,by
        rw [(ha i).2]
        constructor <;> linarith only [hdist,hw₁,hf.mesh.1,hf.mesh.2]⟩
    rw [hr,JointBook.left,hpay,sub_zero]
    have ht' := Ioo_subset_Icc_self ht
    have ha := F.a.density_pos ht' x l
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ => by
        simpa using (hm.ad l i).signed (Or.inl rfl) ha (F.d.density_pos ht' x i)
    exact Finset.sum_nonneg fun k _ => by
      simpa using (hm.ak l k).signed (Or.inl rfl) ha (F.k.density_pos ht' x k)
  have hpos : 0 ≤ ∫ s in (0:ℝ)..H, spaceRate F.P (la l) s := by
    rw [intervalIntegral.integral_of_le hh,← integral_Icc_eq_integral_Ioc]
    exact integral_nonneg_of_ae hrate
  exact hp (by rw [u.backwards l hl 0 (left_mem_Icc.mpr hh),max_eq_right (neg_nonpos.mpr hpos)])

end MiddleLaunch


theorem middle_clear (hH : 128 ≤ H) (hc : IsCutProfile H₀)
    (u : TableRun γ V T F H₀ φ r S y J M)
    (hta : ∀ l ∉ J, Middle H (F.a.X l)) (htd : ∀ i ∈ S, Middle H (F.d.X i)) :
    Exterior F 0 ∧ Exterior F H := by
  have hh : 0 ≤ H := by linarith
  have h₀ : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr hh
  have h₁ : H ∈ Icc (0:ℝ) H := right_mem_Icc.mpr hh
  have hw := u.plan.small.1
  have hs : (meshWidth 0 N)^5 ≤ 1 := pow_le_one₀ hw.le (u.plan.small.2.trans (by norm_num))
  have ht {s : ℝ} (h : s ∈ Icc (H/4-2) (3*H/4+2)) : s ∈ Icc 0 H := by
    constructor <;> linarith only [h.1,h.2,hH]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro x hx l
    rw [TrialBand.labelDensity,(u.plan.left l).2]
    by_cases hz : F.a.m l 0 = 0
    · rw [hz,zero_mul]
    have hm := if h : l ∈ J then compensator_middle u hh h hz else hta l h
    obtain ⟨s,h,k⟩ := hm
    have ha := (acoustic_secants (F.a.lip l) (u.plan.left l).1 h₀ (ht h) (ht h).1).1
    rw [leafShape_zero u.plan.kernel (pow_pos hw 5) (hs.trans (le_trans
      (by linarith only [ha,k.2,h.1,hH,hx.1]) (le_abs_self (x-F.a.X l 0)))),mul_zero]
  · intro x hx i
    rw [TrialBand.labelDensity,(u.plan.right i).2]
    by_cases hi : i ∈ S
    · obtain ⟨s,h,k⟩ := htd i hi
      have ha := (acoustic_secants (F.d.lip i) (u.plan.right i).1 h₀ (ht h) (ht h).1).2
      rw [leafShape_zero u.plan.kernel (pow_pos hw 5) (hs.trans (le_trans
        (by linarith only [ha,k.1,h.1,hH,hx.2]) (neg_le_abs (x-F.d.X i 0)))),mul_zero]
    rw [u.zero _ hi,zero_mul]
  · intro x hx l
    rw [TrialBand.labelDensity,(u.plan.left l).2]
    by_cases hl : l ∈ J
    · rw [u.backwards l hl H h₁]
      simp
    obtain ⟨s,h,k⟩ := hta l hl
    have ha := (acoustic_secants (F.a.lip l) (u.plan.left l).1 (ht h) h₁ (ht h).2).1
    rw [leafShape_zero u.plan.kernel (pow_pos hw 5) (hs.trans (le_trans
      (by linarith only [ha,k.1,h.2,hH,hx.2]) (neg_le_abs (x-F.a.X l H)))),mul_zero]
  intro x hx i
  rw [TrialBand.labelDensity,(u.plan.right i).2]
  by_cases hz : F.d.m i H = 0
  · rw [hz,zero_mul]
  have hm := if h : i ∈ S then htd i h else ordinary_middle u hc hh h hz
  obtain ⟨s,h,k⟩ := hm
  have ha := (acoustic_secants (F.d.lip i) (u.plan.right i).1 (ht h) h₁ (ht h).2).2
  rw [leafShape_zero u.plan.kernel (pow_pos hw 5) (hs.trans (le_trans
    (by linarith only [ha,k.2,h.2,hH,hx.1]) (le_abs_self (x-F.d.X i H)))),mul_zero]


end RateMap
end Glass.Reverse12.Weighted

