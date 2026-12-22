import Paper.Sections.AcousticMotion
import CoverGeometry12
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





private theorem support_index {ι α : Type} [Fintype ι] [DecidableEq α] {p : ι → ℝ}
    {f : ι → α} {l : α} (h : sendSplit f p l ≠ 0) : ∃ j, f j = l := by
  by_contra! hn
  exact h (Finset.sum_eq_zero (fun j _ => by simp [atomSplit,hn j]))

section
variable {D : Fin L → κ → ℝ} {hN : 0 < N} (shape : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (hp : PathUpdates γ F M)
    (hh : 1 < γ) (hc : IsCutProfile H₀)
    (cal : Calibrated γ h δ a b)
    (hd : ∀ l i, D l i = 0 ∨ D l i = 1)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (sl : ∀ t ∈ Ico 0 H, Slice γ V h δ F t)
include shape hp hh hc cal hd hf sl

theorem right_gate {i : κ} (hi : i ∉ S)
    (hs : s ∈ Icc (0:ℝ) H) (hx : x ∈ Ioo (0:ℝ) 1)
    (hm : F.d.m i s = clipped H false (fun _ : Unit => 0) (fun _ z =>
      (meshData γ F H₀ r M hN D z).book.jointRate (ld i)) () s)
    (hn : F.d.labelDensity s x i ≠ 0) : InGate H s x := by
  by_contra he
  have hw := mesh_width_pos 0 hN
  have hdist := density_near shape.kernel shape.small (shape.right i).2 hn
  have e := hp.anchored hw
  let Q := fun t u => (meshData γ F H₀ r M hN D (t,u)).book
  have hrate : (∫ t in Icc 0 s, ∫ u, (Q t u).jointRate (ld i)) ≤ 0 := by
    apply integral_nonpos_of_ae
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht' : t ∈ Ico (0:ℝ) H := ⟨ht.1,ht.2.trans_le hs.2⟩
    apply integral_nonpos_of_ae
    refine Eventually.of_forall fun u => ?_
    obtain ⟨hm',hr,hmask,_⟩ := solved (M := M) (hN := hN) (r := r) (z := (t,u))
      hh hc cal hd ht' (sl _ ht') hf
    obtain ⟨j,hj⟩ := launchTime_step hw ht'
    rw [M.routing_step hN H₀ F.d.X (z := (t,u)) ht' hj] at hr
    have hz : (Q t u).birth i = 0 := by
      change (Q t u).w i * issued (Q t u) = 0
      by_contra hn'
      have hgate : InGate H t u := hmask.active (Or.inl (right_ne_zero_of_mul hn'))
      rw [Schedule.allocAt,ite_eq_left hgate] at hr
      have hne : (Q t u).w i ≠ 0 := left_ne_zero_of_mul hn'
      let A := launchWeight H₀ (meshWidth 0 N) (poolCenter H N (launchTime j) u)
        (Schedule.principalAt F S j)
      have ha : (Q t u).w = sendSplit (M.ordinary j u) A := congrArg Prod.snd hr
      rw [ha] at hne
      obtain ⟨l,hli⟩ := support_index hne
      obtain ⟨_,h₁,h₂⟩ := M.ordinary_spec j l
      rw [hli] at h₁ h₂
      have ht₀ := Ico_subset_Icc_self (launchTime_mem hw j)
      have hle := hj.1.trans ht.2.le
      have h₃ := M.launch_at hw e hi
      rw [h₁,h₂] at h₃
      have hg := (acoustic_secants (F.d.lip i) (shape.right i).1 ht₀ hs hle).2
      apply he
      refine born_gate (X := F.d.X i) (u := launchTime j) ?_ hw hx hdist hle (by linarith only [hg])
      rw [h₃]
      exact (poolCenter_spec l).1
    change (Q t u).jointRate (ld i) ≤ 0
    rw [JointBook.right,hz,add_zero]
    let d := meshData γ F H₀ r M hN D (t,u)
    have heq : (Q t u).JointRules h b (F.a.labelDensity t u) (F.d.labelDensity t u)
        (F.k.labelDensity t u) (meshColumns γ F H₀ S t) d.Tad d.Tak d.Tkd :=
      ⟨M.pairedAt hc hf hj hr,hm'.flag,hm'.ad,hm'.ak,hm'.kd⟩
    exact pay_in_nonpos heq (F.a.density_pos (Ico_subset_Icc_self ht') u)
      (F.d.density_pos (Ico_subset_Icc_self ht') u) (F.k.density_pos (Ico_subset_Icc_self ht') u) i
  have hz : F.d.m i s = 0 := hm.trans (by
    change max (0 + ∫ t in Icc 0 s, ∫ u, (Q t u).jointRate (ld i)) 0 = 0
    rw [zero_add,max_eq_right hrate])
  exact hn (by rw [TrialBand.labelDensity,hz,zero_mul])



theorem left_gate {l : Fin L}
    (hs : s ∈ Icc (0:ℝ) H) (hx : x ∈ Ioo (0:ℝ) 1)
    (hm : F.a.m l s = clipped H true (fun _ : Unit => 0) (fun _ z =>
      (meshData γ F H₀ r M hN D z).book.jointRate (la l)) () s)
    (hn : F.a.labelDensity s x l ≠ 0) : InGate H s x := by
  by_contra he
  have hw := mesh_width_pos 0 hN
  have hdist := density_near shape.kernel shape.small (shape.left l).2 hn
  have e := hp.anchored hw
  let Q := fun t u => (meshData γ F H₀ r M hN D (t,u)).book
  have hrate : 0 ≤ (∫ t in Icc s H, ∫ u, (Q t u).jointRate (la l)) := by
    apply integral_nonneg_of_ae
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht' : t ∈ Ico (0:ℝ) H := ⟨hs.1.trans ht.1,ht.2⟩
    apply integral_nonneg_of_ae
    refine Eventually.of_forall fun u => ?_
    obtain ⟨hm',hr,hmask,_⟩ := solved (M := M) (hN := hN) (r := r) (z := (t,u))
      hh hc cal hd ht' (sl _ ht') hf
    obtain ⟨j,hj⟩ := launchTime_step hw ht'
    rw [M.routing_step hN H₀ F.d.X (z := (t,u)) ht' hj] at hr
    have hz : (Q t u).amount l = 0 := by
      by_contra hn'
      have hgate : InGate H t u := hmask.active (Or.inr ⟨l,hn'⟩)
      rw [Schedule.allocAt,ite_eq_left hgate] at hr
      have hne : (Q t u).u l ≠ 0 := left_ne_zero_of_mul hn'
      let A := launchWeight H₀ (meshWidth 0 N) (poolCenter H N (launchTime j) u)
        (Schedule.principalAt F S j)
      have ha : (Q t u).u = sendSplit (M.payer j u) A := congrArg Prod.fst hr
      rw [ha] at hne
      obtain ⟨i,hli⟩ := support_index hne
      have ht₀ := Ico_subset_Icc_self (launchTime_mem hw j)
      have h₃ : F.a.X l (launchTime j) = poolCenter H N (launchTime j) u i := by
        let d : LaunchSlot H N := (j,poolIndex H N (launchTime j) u i)
        rw [← hli]
        change F.a.X (M.a d) (launchTime j) = _
        rw [e.backward d _ ht₀]
        simp [d,poolCenter]
      apply he
      refine paid_gate (X := F.a.X l) (u := launchTime j) ?_ hw hx hdist
        (ht.1.trans hj.2.le) ?_ ?_
      · rw [h₃]
        exact (poolCenter_spec i).1
      · intro he'
        linarith only [(acoustic_secants (F.a.lip l) (shape.left l).1 hs ht₀ he').1]
      · intro he'
        linarith only [(acoustic_secants (F.a.lip l) (shape.left l).1 ht₀ hs he').2]
    change 0 ≤ (Q t u).jointRate (la l)
    rw [JointBook.left,hz,sub_zero]
    have ht₁ := Ico_subset_Icc_self ht'
    have ha := F.a.density_pos ht₁ u l
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ => by
        simpa using (hm'.ad l i).signed (Or.inl rfl) ha (F.d.density_pos ht₁ u i)
    exact Finset.sum_nonneg fun k _ => by
      simpa using (hm'.ak l k).signed (Or.inl rfl) ha (F.k.density_pos ht₁ u k)
  have hz : F.a.m l s = 0 := hm.trans (by
    change max (-(∫ t in Icc s H, ∫ u, (Q t u).jointRate (la l))) 0 = 0
    rw [max_eq_right (neg_nonpos.mpr hrate)])
  exact hn (by rw [TrialBand.labelDensity,hz,zero_mul])


theorem coverage
    (hleft : ∀ l ∉ J, Central H (F.a.X l)) (hright : ∀ i ∈ S, Central H (F.d.X i))
    (hpay : ∀ l ∈ J, ∀ s ∈ Icc (0:ℝ) H, F.a.m l s =
      clipped H true (fun _ : Unit => 0) (fun _ z =>
        (meshData γ F H₀ r M hN D z).book.jointRate (la l)) () s)
    (hborn : ∀ i ∉ S, ∀ s ∈ Icc (0:ℝ) H, F.d.m i s =
      clipped H false (fun _ : Unit => 0) (fun _ z =>
        (meshData γ F H₀ r M hN D z).book.jointRate (ld i)) () s)
    (hs : s ∈ Icc (0:ℝ) H) (x : ℝ) : Covered F s x := by
  intro hx hn
  have hw := shape.small.2.trans (by norm_num : (1:ℝ)/16 ≤ 1)
  have hl (l : Fin L) : F.a.labelDensity s x l = 0 := by
    by_contra hne
    apply hn
    by_cases h : l ∈ J
    · exact left_gate shape hp hh hc cal hd hf sl hs hx (hpay l h s hs) hne
    have hdist := density_near shape.kernel shape.small (shape.left l).2 hne
    apply central_gate (hleft l h) hs _ hx (hdist.trans hw)
    intro u hu v hv he
    left
    linarith only [(acoustic_secants (F.a.lip l) (shape.left l).1 hu hv he).1]
  have hr (i : κ) : F.d.labelDensity s x i = 0 := by
    by_contra hne
    apply hn
    by_cases h : i ∈ S
    · have hdist := density_near shape.kernel shape.small (shape.right i).2 hne
      apply central_gate (hright i h) hs _ hx (hdist.trans hw)
      intro u hu v hv he
      right
      linarith only [(acoustic_secants (F.d.lip i) (shape.right i).1 hu hv he).2]
    exact right_gate shape hp hh hc cal hd hf sl h hs hx (hborn i h s hs) hne
  exact ⟨fun l _ => Or.inl (hl l),fun l _ => Or.inl (hl l),fun _ i => Or.inr (hr i)⟩
end


end RateMap
end Glass.Reverse12.Weighted

