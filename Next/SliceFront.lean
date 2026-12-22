import Next.AcousticChannels
import Next.PassiveExit

open Real Set
namespace Glass

/-- A spatial discontinuity recorded on the slice. The auxiliary jump
is expressed in the same log pressure, velocity, entropy coordinates. -/
inductive SliceFront where
  | wave (p : ℝ × ℝ × ℝ) (i : Fin 3) (σ : ℝ)
  | auxiliary (e : ℝ × ℝ × ℝ)

noncomputable section
namespace SliceFront

def deltaState (γ : ℝ) : SliceFront → ℝ × ℝ × ℝ
  | wave p i σ => spaceWave γ i σ p - p
  | auxiliary e => e

def left : SliceFront → ℝ
  | wave _ i σ => if i = 0 then σ else 0
  | auxiliary _ => 0

def right : SliceFront → ℝ
  | wave _ i σ => if i = 2 then σ else 0
  | auxiliary _ => 0

def extra : SliceFront → ℝ
  | wave _ _ _ => 0
  | auxiliary e => ‖e‖

def Small (γ V : ℝ) : SliceFront → Prop
  | wave p _ σ => |p.1| ≤ V ∧ |p.2.2 - entropy γ (reference γ)| ≤ V ∧ |σ| ≤ V
  | auxiliary _ => True

def cost (C V : ℝ) (f : SliceFront) :=
  C * V * (|f.left| + |f.right|) + 2*f.extra

theorem channels {γ : ℝ} (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : ℝ}, 0 ≤ V → V ≤ 1 →
    ∀ f : SliceFront, Small γ V f →
      let u := f.deltaState γ
      |u.2.1 + u.1 - 2*f.right| ≤ f.cost C V ∧
      |u.2.1 - u.1 - 2*f.left| ≤ f.cost C V := by
  obtain ⟨C,hC,H⟩ := acoustic_channels hg
  refine ⟨C,hC,?_⟩
  intro V hv hv' f hf u
  cases f with
  | wave p i σ =>
    dsimp only [u,cost,extra,deltaState]
    rw [mul_zero,add_zero]
    exact H hv hv' p i σ hf.1 hf.2.1 hf.2.2
  | auxiliary e =>
    simp only [u,deltaState,extra,cost,left,right,abs_zero,zero_add,mul_zero,sub_zero]
    have h₁ : |e.1| ≤ ‖e‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h₂ : |e.2.1| ≤ ‖e‖ := by
      rw [Prod.norm_def,Prod.norm_def]
      exact (le_max_left _ _).trans (le_max_right _ _)
    constructor
    · exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])
    · exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

end SliceFront
end
end Glass

