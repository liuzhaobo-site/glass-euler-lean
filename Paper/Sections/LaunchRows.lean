import Paper.Sections.LaunchResolution
import Paper.Sections.LaunchGap

/-! §8.3. From the actual formula for ordinary launches to both types
of d separation. Only spacing on the grid at launch is input. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

def LaunchRows (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ) (S : Finset κ) : Prop :=
  ∃ τ : κ → ℝ, LaunchMotion γ F S τ ∧ (∀ i ∉ S, F.d.m i 0 = 0) ∧
    (∀ i ∉ S, ∀ j ∉ S, τ i = τ j → i ≠ j →
      meshWidth 0 N ≤ |F.d.X i (τ i) - F.d.X j (τ i)|) ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, LaunchStencil F S H₀ τ (F.P s x).w

theorem launch_rows (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop, ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ} {O S : Finset κ}
      {J : Finset (Fin L)} {y : ν → ℝ} {W : Weights N c b}
      {r : Fin (10*N) ≃ ν} {tag : CellTag (Fin L) N n} {u : Fin (n+1) → Fin (10*N) → κ},
      F.Valid γ (reference γ) c b → MeshSchedule J tag W F r u y O S φ →
      MeshRows γ F H₀ r tag u S → PrincipalMotion γ F S →
      (∀ᵐ t ∂dx H, CenterFlow F t) → LaunchRows γ F H₀ S →
      (∀ t ∈ Icc 0 H, ∀ i ∉ S, 0 < F.d.m i t → ∀ j ∈ S,
        (meshWidth 0 N - (meshWidth 0 N)^5)/2 ≤
          |F.d.X i t - (F.d.X j t - (meshWidth 0 N)^5)|) ∧
      LaunchSteps F S ∧ OrdinarySpeed γ F S := by
  obtain ⟨η,_,hη,_,hu⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  obtain ⟨α,hα,ha⟩ := launch_gap hg hH
  refine ⟨min 1 (min α (η/11)),by positivity,?_⟩
  intro b hb c hc' n
  obtain ⟨hb₁,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨hbα,hbη⟩ := le_min_iff.mp hb'
  filter_upwards [schedule_resolution (γ := γ) hH hc ⟨hb.1,hb₁⟩ hc'.2 n] with N hr
  intro κ ν _ _ L F φ O S J y W r tag u hv hm hrow hp hf hl
  obtain ⟨τ,hτ,hz,hsp,hw⟩ := hl
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc'.2).2
  norm_num at h₀
  obtain ⟨ht,hs,_⟩ := hu (11*b) ⟨mul_nonneg (by norm_num) hb.1.le,
    by linarith only [hbη]⟩ hv.motion hd hv.eq h₀
  have hres := hr hv hm hrow
  refine ha b ⟨hb.1,hbα⟩ c hc' hv hm.mesh hp hf hτ ⟨?_,?_⟩
    (fun i hi => hz i (Finset.mem_compl.mp hi)) ?_
  · rintro i hi ⟨t,ht',hm'⟩ j hj
    exact (ordinary_launch_far hc hm.mesh.small.1 hres ht hs hz hw hi
      ⟨(hτ.time i hi).1.trans ht'.1,ht'.2⟩ hm' j hj).le
  · exact fun i hi j hj he hn _ _ => hsp i hi j hj he hn
  filter_upwards [hw] with t h
  filter_upwards [h] with x hx
  exact fun i _ => (hx.weights hc hm.mesh.small.1 hres).1 i

end Glass
