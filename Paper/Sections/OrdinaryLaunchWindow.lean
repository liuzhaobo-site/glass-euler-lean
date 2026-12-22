import Paper.Sections.OrdinaryTube

/-! §§8.3, 9.3. From the same-launch geometric separation and the
birth fractions to a single ordinary-window constant, uniformly over runs. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

/-- The launch classes are not required to be inhabited. In the fraction
bound, the denominator uses the total weight in the same launch step. -/
def LaunchSteps {H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ]
    (F : MeshRun (Fin L) κ ν N n H) (S : Finset κ) : Prop :=
  let w := meshWidth 0 N
  (∀ i ∈ Sᶜ, F.d.m i 0 = 0) ∧
  ∃ (σ : Type) (_ : Fintype σ) (g : κ → σ),
    (∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ i ∈ Sᶜ,
      (F.P t x).w i ≤ 4*√w*(∑ j with g j = g i, (F.P t x).w j)) ∧
    ∀ t ∈ Icc 0 H, ∀ i ∈ Sᶜ, ∀ j ∈ Sᶜ, g i = g j →
      0 < F.d.m i t → 0 < F.d.m j t → i ≠ j → w/2 ≤ |F.d.X i t-F.d.X j t|

theorem launch_window {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {φ : ℝ → ℝ} {S O : Finset κ}
      {J : Finset (Fin L)} {y : ν → ℝ},
      F.Valid γ (reference γ) c b →
      MeshPlan F.a F.d F.k F.P y J O φ (meshWidth 0 N) → LaunchSteps F S →
      OrdinaryWindow F S C (bandsMass F.a F.d F.k 0) := by
  let h := stateMatrix γ (reference γ) 0 0
  have hh : 0 < h := exp_pos _
  obtain ⟨η,B,hη,hB,hu⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  let K := 8*(2*B/h)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨min 1 (η/11),4*exp (K*η)*(24*(2*B/h)),by positivity,by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n F φ S O J y hv hp hl
  let V := bandsMass F.a F.d F.k 0
  let w := meshWidth 0 N
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  have ht := left_mem_Icc.mpr hH
  have hV : V ∈ Icc (0:ℝ) η := ⟨add_nonneg
    (add_nonneg (F.a.nonneg_total ht) (F.d.nonneg_total ht)) (F.k.nonneg_total ht),
    h₀.trans (by linarith only [hbη])⟩
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  obtain ⟨ht',hs,_⟩ := hu _ hV hv.motion hd hv.eq le_rfl
  obtain ⟨hz,σ,inst,g,hshare,hsep⟩ := hl
  intro t hmem a
  have hw : w ≤ 1/4 := hp.small.2.trans (by norm_num)
  have hi := ht'.ordinary_interval hs hH hh hB.le Sᶜ g hz hshare (fun i _ => (hp.right i).2)
    hp.kernel hp.small.1 hw hmem (hsep t hmem) a
  apply hi.trans
  calc
    (4*exp (K*V))*√w*(24*(2*B/h)*V^2) ≤ (4*exp (K*η))*√w*(24*(2*B/h)*V^2) := by
      have := hV.2
      gcongr
    _ = _ := by ring

end Glass
