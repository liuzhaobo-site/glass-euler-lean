import Paper.Sections.Leg
import Paper.Sections.Segment

/-! Global control by finitely many local transfers along the compact
segment in log pressure, velocity and entropy (§2.2). -/

namespace Glass

theorem global_of_termination (term : TerminationTarget) (reset : ConstantControl) :
    GlobalTarget := by
  intro γ L hg hL a b ha hb hab η hη
  have hgap : entropy γ (conserved γ a) < entropy γ (conserved γ b) := by
    rwa [entropy_conserved hg ha.1, entropy_conserved hg hb.1]
  obtain ⟨K,hK,hphys,divide⟩ :=
    subdividePath hg (physical_conserved hg ha) (physical_conserved hg hb) hgap
  obtain ⟨d,hd,step⟩ := leg_local term reset hg hL hη hK hphys
  obtain ⟨n,hn,u,h₀,h₁,hu,hs⟩ := divide d hd
  have one (i : ℕ) (hi : i < n) :
      ∃ T, Leg γ L T η (primitive γ (u i)) (primitive γ (u (i+1))) :=
    step _ (hu i hi.le) _ (hu (i+1) hi) (hs i hi).1 (sub_pos.mp (hs i hi).2.2)
  have chain (i : ℕ) (hi : 0 < i) (hle : i ≤ n) :
      ∃ T, Leg γ L T η (primitive γ (u 0)) (primitive γ (u i)) := by
    induction i with
    | zero => exact (lt_irrefl _ hi).elim
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact one 0 hn
      obtain ⟨T,hT⟩ := ih hpos (Nat.le_of_succ_le hle)
      obtain ⟨S,hS⟩ := one i hle
      exact ⟨T+S,leg_trans hg hT hS⟩
  obtain ⟨T,hleg⟩ := chain n hn le_rfl
  rw [h₀,h₁,primitive_conserved hg ha.1,primitive_conserved hg hb.1] at hleg
  obtain ⟨hT,ε,hε,solve⟩ := hleg
  refine ⟨ε,T,hε,hT,?_⟩
  intro f hf
  obtain ⟨w,hw,hphys',hlip,hi,he,_,htv⟩ := solve f hf
  exact ⟨w,hw,hphys',hlip,hi,he,htv⟩

end Glass
