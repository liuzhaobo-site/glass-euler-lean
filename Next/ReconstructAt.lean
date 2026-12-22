import Paper.Sections.SpatialTrial

/-! §§7.3,8.4. Freeze masses alone at the time of evaluation. This keeps
all centres, including those at time zero used for the cuts, unchanged.
No bound on the sum of separate time suprema is needed for a slice. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H t : ℝ} {ι : Type} {j : SpeedBand}

def TrialBand.freezeMass (a : TrialBand ι j H) (ht : t ∈ Icc 0 H) : TrialBand ι j H :=
  { a with
    m := fun l _ => a.m l t
    cont := fun _ => continuousOn_const
    pos := fun i _ _ => a.pos i t ht }

theorem TrialBand.freezeMass_total [Fintype ι] (a : TrialBand ι j H) (ht : t ∈ Icc 0 H) :
    (a.freezeMass ht).total H = ∑ i, a.m i t := by
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_,_,he,_⟩ := runningMass_attains ((a.freezeMass ht).cont i)
    (right_mem_Icc.mpr (ht.1.trans ht.2))
  exact he

theorem reconstruction_at {γ : ℝ} (hg : 1 < γ) (p : State) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {H : ℝ}
      (a : TrialBand (Fin L) .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
      (H₀ : ℝ → ℝ) (w : ℝ) (S : Finset κ) (A : GasMatrix),
      IsCutProfile H₀ → (∃ h v s, 0 < h ∧ 0 < s ∧ A = triGroup h v s) →
      ‖A - stateMatrix γ p‖ ≤ 1 → ∀ V : ℝ, V ≤ δ → ∀ t ∈ Icc 0 H,
      (∑ l, a.m l t) + (∑ i, d.m i t) + (∑ r, k.m r t) ≤ 2*V →
      ∃ u : Profile, Reconstructed γ (spatialR γ a d k H₀ w S t) A (C*V) u := by
  obtain ⟨δ,C,hδ,hC,hr⟩ := reconstruction hg p
  refine ⟨δ,C,hδ,hC,?_⟩
  intro L κ ν _ _ H a d k H₀ w S A hc hA hp V hv t ht hm
  have hb : bandsMass (a.freezeMass ht) (d.freezeMass ht) (k.freezeMass ht) H ≤ 2*V := by
    simpa only [bandsMass,TrialBand.freezeMass_total] using hm
  obtain ⟨U,hU⟩ := hr _ _ _ H₀ w S (fun _ => A) hc (fun _ _ => hA)
    (fun _ _ => hp) V hv hb
  exact ⟨U t,hU t ht⟩

end Glass
