import Paper.Sections.LaunchStencil

/-! §8.1–3. No positive ordinary mass can be created by a launch row
that assigns zero weight to this label. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

variable {V h B C K : ℝ} {τ : κ → ℝ}

theorem ordinary_launch_far (hc : IsCutProfile H₀) (hw : 0 < meshWidth 0 N)
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (ht : BookTrial F.a F.d F.k F.P h B) (hs : TotalStrength F.a F.d F.k F.P C K V)
    (hz : ∀ i ∉ S, F.d.m i 0 = 0)
    (hl : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, LaunchStencil F S H₀ τ (F.P t x).w)
    {i : κ} (hi : i ∉ S) (hmem : t ∈ Icc 0 H) (hm : 0 < F.d.m i t) :
    ∀ j ∈ S, meshWidth 0 N < |F.d.X i (τ i) - F.d.X j (τ i)| := by
  intro j hj
  by_contra! h
  have he : (∫ s in Icc 0 H, credit F.P H i s) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ht.rows,hl,ae_restrict_mem measurableSet_Icc] with s hs' hrow hsm
    rw [credit,indicator_of_mem hsm]
    apply integral_eq_zero_of_ae
    filter_upwards [hs',hrow] with x hx he
    obtain ⟨_,_,_,_,hh⟩ := hx
    have hn : (F.P s x).w i = 0 := le_antisymm
      (le_of_not_gt fun hp => h.not_gt ((he.weights hc hw hr).2 i hp j hj)) (hh.weight.1 i)
    exact (F.P s x).birth_zero i hn
  have hb := ht.ordinary_credit_bound hs (hz i hi) hmem
  rw [he,mul_zero] at hb
  exact hm.not_ge hb

end Glass
