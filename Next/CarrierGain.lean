import Next.CarrierLink
import Next.LinkCost
import Next.LinkedGain

open Finset Set MeasureTheory
namespace Glass

theorem carrier_gain {α : Type} [Fintype α] [DecidableEq α] {N : ℕ} {L R : ℕ → Finset α}
    {P : EntropyRows} {H : MeetingOrder α N L R} {E : Bool → P.Edge → Finset α}
    {γ X A T W B : ℝ} {f g : Profile} (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (h : P.Carries H E) (hm : ∀ d i, P.linkMass d i = ∑ a ∈ E d i, w a)
    (hs : H.moving w N ≤ A) (hp : P.Valid γ T W B)
    (he : ∀ᵐ y ∂dx 1, P.changeS y = entropy γ (g (X*y)) - entropy γ (f (X*y))) :
    RecordedGain γ X A T W B f g := by
  obtain ⟨next,hn,ha⟩ := EntropyRows.carrier_link h
  refine linked_gain hn hp ?_ he
  refine le_trans (P.link_cost next w H.born (fun i => i.1.val)
    (univ.filter (fun a => H.born a ≤ N ∧ H.family a ≠ 1)) E hw ?_ hm ?_ ha) hs
  · intro d i a hi
    obtain ⟨hb,_,_,hf⟩ := h.2.1 d i a hi
    have hN := h.1
    have ht := i.1.isLt
    exact mem_filter.mpr ⟨mem_univ _,by omega,by rw [hf]; cases d <;> decide⟩
  intro d i e j heq a hi hj
  obtain ⟨_,_,pi,fi⟩ := h.2.1 d i a hi
  obtain ⟨_,_,pj,fj⟩ := h.2.1 e j a hj
  have hf := fi.symm.trans fj
  refine ⟨?_, EntropyRows.edge_ext heq (pi.symm.trans
    ((congrArg (fun n => H.pos n a) heq).trans pj))⟩
  cases d <;> cases e <;> simp_all only [Bool.false_eq_true, ite_false, ite_true] <;> omega

end Glass
