import FreeRate12
import FreeBook12
noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x B : ℝ} {L N n : ℕ} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}




namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    




open Rank
variable {ρ d C K D : ℝ} {A₀ : ℝ≥0} {J : Finset (Fin L)}
    {u : X → ℝ → SliceState L κ (Tags N)}




namespace Layout
section
variable {α β I : Type} [Fintype I] (E : I ≃ α ⊕ β)

def first : Finset I := Finset.univ.filter fun i => ∃ j, E i = Sum.inl j
def second : Finset I := Finset.univ.filter fun i => ∃ j, E i = Sum.inr j

theorem first_iff (i : I) : i ∈ first E ↔ ∃ j, E i = Sum.inl j := by simp [first]
theorem second_iff (i : I) : i ∈ second E ↔ ∃ j, E i = Sum.inr j := by simp [second]

def firstEquiv : α ≃ ↥(first E) :=
  Equiv.ofBijective (fun j => ⟨E.symm (.inl j),(first_iff E _).mpr ⟨_,E.apply_symm_apply _⟩⟩)
    ⟨fun _ _ h => Sum.inl.inj (E.symm.injective (congrArg Subtype.val h)),by
      rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := (first_iff E i).mp hi
      exact ⟨j,Subtype.ext (E.symm_apply_eq.mpr hj.symm)⟩⟩

def secondEquiv : β ≃ ↥(second E) :=
  Equiv.ofBijective (fun j => ⟨E.symm (.inr j),(second_iff E _).mpr ⟨_,E.apply_symm_apply _⟩⟩)
    ⟨fun _ _ h => Sum.inr.inj (E.symm.injective (congrArg Subtype.val h)),by
      rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := (second_iff E i).mp hi
      exact ⟨j,Subtype.ext (E.symm_apply_eq.mpr hj.symm)⟩⟩

def grid : β ≃ {i // i ∉ first E} :=
  Equiv.ofBijective (fun j => ⟨E.symm (.inr j),by simp [first_iff]⟩)
    ⟨fun _ _ h => Sum.inr.inj (E.symm.injective (congrArg Subtype.val h)),by
      rintro ⟨i,hi⟩
      cases he : E i with
      | inl j => exact False.elim (hi ((first_iff E i).mpr ⟨j,he⟩))
      | inr j => exact ⟨j,Subtype.ext (E.symm_apply_eq.mpr he.symm)⟩⟩

theorem size [Fintype α] : Fintype.card (first E) = Fintype.card α :=
  (Fintype.card_congr (firstEquiv E)).symm
end

variable (A : Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N)
    (D₀ : κ ≃ Fin n ⊕ LaunchSlot H N)

def plan : Schedule H N (first D₀) (second A) :=
  ⟨⟨grid D₀⟩,secondEquiv A⟩

theorem principals : Fintype.card (first D₀) = n :=
  (size D₀).trans (Fintype.card_fin _)

theorem assignment (σ : Chart L) (j : LaunchSlot H N) :
    A (σ ((ranked (plan A D₀) σ).a j)) = Sum.inr j := by
  change A (σ (σ.symm (A.symm (.inr j)))) = _
  rw [σ.apply_symm_apply,A.apply_symm_apply]

theorem place {i : κ} (hi : i ∉ first D₀) :
    let T := (plan A D₀).d
    D₀ i = Sum.inr (T.grid.symm ⟨i,hi⟩) := by
  intro T
  have h : D₀.symm (.inr (T.grid.symm ⟨i,hi⟩)) = i :=
    congrArg Subtype.val (T.grid.apply_symm_apply ⟨i,hi⟩)
  exact (D₀.symm_apply_eq.mp h).symm

theorem targets (σ : Chart L) :
    Nonempty (↥((labels (second A) σ)ᶜ) ≃ ↥(first D₀) × Tags N) := by
  let U := labels (second A) σ
  have h (l : Fin L) : l ∈ U ↔ ∃ j, A (σ l) = Sum.inr j := by simp [U,labels,second_iff]
  let E : (Fin n × Tags N) ≃ ↥(Uᶜ) := Equiv.ofBijective
    (fun j => ⟨σ.symm (A.symm (.inl j)),by simp [h]⟩)
    ⟨fun _ _ he => Sum.inl.inj (A.symm.injective (σ.symm.injective (congrArg Subtype.val he))),by
      rintro ⟨i,hi⟩
      cases he : A (σ i) with
      | inl j => exact ⟨j,Subtype.ext (σ.symm_apply_eq.mpr (A.symm_apply_eq.mpr he.symm))⟩
      | inr j => exact False.elim ((Finset.mem_compl.mp hi) ((h i).mpr ⟨j,he⟩))⟩
  exact ⟨E.symm.trans (Equiv.prodCongr (firstEquiv D₀) (Equiv.refl _))⟩


def designated (l : Fin L) (i : κ) : ℝ :=
  if ∃ q : Fin n × Tags N, A l = Sum.inl q ∧ D₀ i = Sum.inl q.1 then 1 else 0

omit [Fintype κ] in
theorem binary (l : Fin L) (i : κ) :
    designated A D₀ l i = 0 ∨ designated A D₀ l i = 1 := by
  unfold designated
  split <;> simp

omit [Fintype κ] in
theorem designated_at (q : Fin n × Tags N) :
    designated A D₀ (A.symm (.inl q)) (D₀.symm (.inl q.1)) = 1 := by
  unfold designated
  exact if_pos ⟨q,A.apply_symm_apply _,D₀.apply_symm_apply _⟩

theorem available (H : ℝ) (n N : ℕ) :
    ∃ (L : ℕ), Nonempty (Fin L ≃ (Fin n × Tags N) ⊕ LaunchSlot H N) :=
  ⟨_,⟨(Fintype.equivFin _).symm⟩⟩

end Layout



end RateMap
end Glass.Reverse12.Weighted

