import Next.SlabMass
import Paper.Sections.Stop
import Paper.Sections.SliceLimit

open Set Real MeasureTheory
namespace Glass

variable {n : ℕ}

structure TrainData (n : ℕ) (c b : ℝ) where
  w : Fin n → ℝ
  z : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i ≤ √c*b
  ordered : Monotone z
  positions : ∀ i, z i ∈ Icc (0:ℝ) (1/2)

noncomputable def trainQ (b : ℝ) (w z : Fin n → ℝ) (x : ℝ) :=
  b + ∑ i, if x < -z i then w i else 0

noncomputable def trainState (γ q : ℝ) :=
  gasState γ q q (entropy γ (reference γ))

/-- n = N-1 internal cell edges. Endpoint representatives use the
background state, and give the same interior data classes. -/
noncomputable def train (γ b : ℝ) (w z : Fin n → ℝ) (f : Profile) : Profile :=
  fun x => if x ∈ Ioo (0:ℝ) 1 then f x else
    if x ∈ Ioo (-1:ℝ) 0 then trainState γ (trainQ b w z x) else reference γ

theorem train_spec {γ b : ℝ} (hg : 1 < γ) (w z : Fin n → ℝ) (f : Profile) :
    (∀ x ∈ Ioo (0:ℝ) 1, train γ b w z f x = f x) ∧
    (∀ x ∉ Icc (-1:ℝ) 1, train γ b w z f x = reference γ) ∧
    ∀ x ∈ Ioo (-1:ℝ) 0,
      Physical γ (train γ b w z f x) ∧
      entropy γ (train γ b w z f x) = entropy γ (reference γ) ∧
      log (pressure γ (train γ b w z f x)) = trainQ b w z x ∧
      train γ b w z f x 1 = trainQ b w z x := by
  refine ⟨fun x hx => by simp [train,hx],?_,?_⟩
  · intro x hx
    have h₁ : x ∉ Ioo (0:ℝ) 1 := fun h => hx ⟨by linarith [h.1],h.2.le⟩
    have h₂ : x ∉ Ioo (-1:ℝ) 0 := fun h => hx ⟨h.1.le,by linarith [h.2]⟩
    simp [train,h₁,h₂]
  intro x hx
  have h₁ : x ∉ Ioo (0:ℝ) 1 := fun h => hx.2.not_ge h.1.le
  rw [train,ite_eq_right h₁,ite_eq_left hx,trainState]
  exact ⟨gasState_physical hg _ _ _,gasState_entropy hg _ _ _,
    by rw [gasState_pressure hg,log_exp],rfl⟩

theorem train_zero {γ : ℝ} (hg : 1 < γ) : trainState γ 0 = reference γ := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  have h₁ : pressure γ (reference γ) = 1 :=
    pressure_conserved hg (w := triple γ 0 1) (one_pos.trans hg)
  have h := gasState_surj hg hp
  rw [h₁,log_one] at h
  exact h

end Glass
