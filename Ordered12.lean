import Window12

/-! A continuous principal gap cannot change orientation under the
absolute separation of the true launch windows. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T : ℝ} {L N n m : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {S : Finset κ} {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y : ν → ℝ}
    {τ : κ → ℝ} {J : Finset (Fin L)} {P : ℝ → ℕ → ℝ} {z : ℕ → ℝ}

theorem SiteRun.ordered (u : SiteRun γ V T F H₀ φ r S y J τ)
    (hg : 1 < γ) (hc : IsCutProfile H₀)
    (hV : V ≤ 1/24) (hb : TrialBand.BandBounds F.a F.d F.k V)
    (hwave : ∀ i, 1 ≤ i → i ≤ m → ∃ j ∈ S, (∀ s, F.d.X j s = P s i) ∧
      F.d.X j 0 = H/2+32*z i)
    (t : ℝ) (ht : t ∈ Icc 0 H) (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m)
    (hj : 1 ≤ j) (hj' : j ≤ m) (hz : z i < z j) :
    16*(z j-z i) ≤ P t j-P t i := by
  have hh := ht.1.trans ht.2
  obtain ⟨a,ha,xa,ea⟩ := hwave i hi hi'
  obtain ⟨b,hb',xb,eb⟩ := hwave j hj hj'
  have hne : b ≠ a := by
    intro h
    rw [h] at eb
    linarith only [ea,eb,hz]
  have hl := (motion_and_starts u.launched u.plan.small.1 u.bd hc).1
  have gap (s : ℝ) (hs : s ∈ Icc 0 H) : 16*(z j-z i) ≤ |F.d.X b s-F.d.X a s| := by
    have h₀ : meshWidth 0 N - (meshWidth 0 N)^5 ≤
        |launchEdge F S b 0-launchEdge F S a 0| := by
      simp only [launchEdge,hb',ha,↓reduceIte,sub_sub_sub_cancel_right]
      exact (sub_le_self _ (pow_nonneg u.plan.small.1.le _)).trans (u.starts b hb' a ha hne).le
    have h := window_separated hl hg u.motion u.plan u.principal u.centers hb hV
      (left_mem_Icc.mpr hh) b a (Or.inl hb') (Or.inl ha) h₀ s hs
    simp only [launchEdge,hb',ha,↓reduceIte,sub_sub_sub_cancel_right,ea,eb] at h
    exact le_trans (by linarith only [le_abs_self (H/2+32*z j-(H/2+32*z i))]) h
  rw [← xb,← xa]
  have hpos : 0 ≤ F.d.X b t-F.d.X a t := by
    by_contra! hneg
    have hsub : Icc 0 t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
    have hcont := ((F.d.lip b).continuousOn.sub (F.d.lip a).continuousOn).mono hsub
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1 hcont
      (show 0 ∈ Icc (F.d.X b t-F.d.X a t) (F.d.X b 0-F.d.X a 0) from
      ⟨hneg.le,by linarith only [ea,eb,hz]⟩)
    change F.d.X b s-F.d.X a s = 0 at he
    have hg' := gap s (hsub hs)
    rw [he,abs_zero] at hg'
    linarith only [hz,hg']
  exact (gap t ht).trans_eq (abs_of_nonneg hpos)

end Glass.Reverse12.Weighted
