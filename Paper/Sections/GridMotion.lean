import Paper.Sections.LaunchRows
import Paper.Sections.WaveShared
import Paper.Sections.WaveSplit
import Paper.Sections.StrongVector

/-! §§8.3,9.3. A fixed point with the prescribed launches and velocities
automatically meets the separation and transport hypotheses. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H t w γ b c : ℝ} {L N n : ℕ} {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {κ ν : Type} [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}

def GridMotion (γ : ℝ) (H₀ φ : ℝ → ℝ) (J : Finset (Fin L)) (tag : CellTag (Fin L) N n)
    (W : Weights N c b) (F : MeshRun (Fin L) κ ν N n H) : Prop :=
  ∃ (r : Fin (10*N) ≃ ν) (i : Fin (n+1) → Fin (10*N) → κ) (y : ν → ℝ)
    (O S : Finset κ) (w : ℕ → Fin (10*N) → ℝ),
    MeshSchedule J tag W F r i y O S φ ∧ MeshRows γ F H₀ r tag i S ∧
    RealCosts F H₀ φ i w ∧ Monotone (fun l => F.a.X l 0) ∧ PrincipalMotion γ F S ∧
    F.Observables γ ∧ (∀ t ∈ Icc 0 H,
      (∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) ∧ ∀ i, F.v t (ld i) ≤ 0) ∧
    MeshGenerators γ F H₀ S ∧ (∀ᵐ t ∂dx H, CenterFlow F t) ∧
    WaveMotion γ F H₀ ∧ LaunchRows γ F H₀ S ∧
    Nonempty (↥J ≃ Fin (10*N) × Fin ⌈H/meshWidth 0 N⌉₊)

theorem grid_kinematics (hg : 1 < γ) (hH : 0 ≤ H) (hc : IsCutProfile H₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop, ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))},
      F.Valid γ (reference γ) c b → F.Seeded J z tag →
      GridMotion γ H₀ φ J tag W F → Kinematics γ H₀ φ J tag W F := by
  obtain ⟨α,hα,ha⟩ := wave_split hg hH hc
  obtain ⟨β,hβ,hd⟩ := launch_rows hg hH hc
  refine ⟨min α β,lt_min hα hβ,?_⟩
  intro b hb c hc' n
  obtain ⟨hba,hbd⟩ := le_min_iff.mp hb.2
  filter_upwards [ha b ⟨hb.1,hba⟩ c hc',hd b ⟨hb.1,hbd⟩ c hc' n,
    wave_shared hH hc n] with N h₁ h₂ h₃
  intro κ ν _ _ L J tag F W z hv hseed hm
  obtain ⟨r,i,y,O,S,w,h,hr,hw,hmono,hp,ho,hv',hg',hf,hwm,hl,⟨e⟩⟩ := hm
  have hs := h₃ hseed e hmono hwm hf
  have hsplit := (h₁ hv h.mesh.kernel (fun l => (h.mesh.left l).2) hs hwm hf).2
  obtain ⟨hgap,hstep,hspd⟩ := h₂ hv h hr hp hf hl
  exact ⟨r,i,y,O,S,w,h,hr,hw,hs,hp,ho,hv',hg',⟨hsplit,hgap⟩,hf,hwm,hstep,hspd⟩

end Glass
