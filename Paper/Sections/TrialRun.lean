import Paper.Sections.GenerationBudget
import Paper.Sections.JointHit
import Paper.Sections.TargetDomain
import Paper.Sections.Joint

/-! §§6,8,9. Parameters of a trial before any fixed point. The domain
does not depend on the trajectories being constructed. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
    {J : Finset ι} {n : ℕ} {c b : ℝ}

abbrev Slot {ι : Type} (J : Finset ι) (n : ℕ) (α : Type) :=
  ((ι → ℝ) × (↥J → ℝ)) × (Fin n → α → ℝ)

def slotDomain (J : Finset ι) (n : ℕ) (α : Type) [Fintype α] (H c b : ℝ) :
    Set (Slot J n α) :=
  jointHitDomain J H (generationMass c b 0) ×ˢ targetDomain n α c b

omit [Fintype ι] in
theorem slot_spec (J : Finset ι) (n : ℕ) (α : Type) [Fintype α]
    (hH : 0 ≤ H) (hb : 0 < b) (c : ℝ) :
    IsCompact (slotDomain J n α H c b) ∧ Convex ℝ (slotDomain J n α H c b) ∧
    (slotDomain J n α H c b).Nonempty := by
  obtain ⟨ht,hv,hn⟩ := targetDomain_spec n α (c := c) hb
  have hm : 0 ≤ generationMass c b 0 := by unfold generationMass; positivity
  exact ⟨(jointHitDomain_compact J H _).prod ht,(jointHitDomain_convex J H _).prod hv,
    (jointHitDomain_nonempty J hH hm).prod hn⟩

structure TrialRun (ι κ ν α : Type) (n : ℕ) (H : ℝ) where
  a : TrialBand ι .a H
  d : TrialBand κ .d H
  k : TrialBand ν .k H
  P : ℝ → ℝ → CrossingBook ι κ ν
  U : Path
  A : ℝ → GasMatrix
  v : ℝ → Labels ι κ ν → ℝ
  m : ℝ → Labels ι κ ν → ℝ
  R : ℝ → Labels ι κ ν → GasMatrix
  τ : ι → ℝ
  y : ι → ℝ
  W : Fin n → α → ℝ

namespace TrialRun

variable (F : TrialRun ι κ ν α n H)

def update (J : Finset ι) (c b : ℝ) : Slot J n α :=
  (jointHit F.a F.P J F.τ F.y, targetUpdate F.W c b)

structure Valid (γ : ℝ) (p : State) (c b : ℝ) : Prop where
  motion : BookMotion F.a F.d F.k γ p F.U F.A F.v F.m F.R
  rows : MeasurableRows F.P
  ba : F.a.Balances (spaceRate F.P ∘ la)
  bd : F.d.Balances (spaceRate F.P ∘ ld)
  bk : F.k.Balances (spaceRate F.P ∘ lk)
  eq : BookEquations F.a F.d F.k F.P γ F.U F.v F.R
  init : GenerationInputs F.a F.d F.k c b n 4
  vel : ∀ l, AcousticBand H (-1) (F.a.X l)
  time : ∀ l, F.τ l ∈ Icc 0 H
  cell : ∀ l, F.y l ∈ Icc (-1:ℝ) 2
  positive : ∀ j i, 0 ≤ F.W j i

def Initial (J : Finset ι) (z : Slot J n α) : Prop :=
  ((fun l => F.a.X l 0),fun j : J => F.a.m j 0) = z.1

omit [Fintype ι] in
theorem fixed (z : Slot J n α) (hi : F.Initial J z) (hf : F.update J c b = z) :
    (∀ l, F.a.X l (F.τ l) = F.y l) ∧
      (∀ l ∈ J, F.a.m l 0 = compUpdate F.P H l) ∧
      z.2 = targetUpdate F.W c b := by
  have h₁ : jointHit F.a F.P J F.τ F.y = ((fun l => F.a.X l 0),fun j : J => F.a.m j 0) :=
    (congrArg Prod.fst hf).trans hi.symm
  exact ⟨(jointHit_fixed.mp h₁).1,(jointHit_fixed.mp h₁).2,congrArg Prod.snd hf.symm⟩

end TrialRun
end Glass
