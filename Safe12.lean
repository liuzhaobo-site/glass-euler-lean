import Seed12
open Finset
noncomputable section
namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12 StartRow12

def residual (b : SlabData) :=
  ∑ j with orientation (b.f j) = 1 ∧ 1/2 < slabPos b 0 j, size (b.f j)

namespace Base
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)
def returned (i : h.book.Key) : Prop :=
  h.labels.birth i = 0 ∧ h.labels.dir i = 1 ∧ h.path i 0 0 ≤ 1/2

theorem return_data (i : h.book.Key) (hi : h.returned i) :
    h.labels.birth i = 0 ∧ h.labels.kind i = 2 := by
  refine ⟨hi.1,?_⟩
  by_contra hn
  have hh := hi.2.1
  norm_num [Transfers.dir,hn] at hh

open scoped Classical in
theorem residual_eq :
    (∑ i with h.labels.birth i = 0 ∧ h.labels.dir i = 1 ∧ ¬h.returned i, h.labels.amount i)
      = residual (x.b 0) := by
  rw [h.sum_initial (fun i => h.labels.dir i = 1 ∧ ¬h.returned i),residual,sum_filter,sum_filter]
  apply sum_congr rfl
  intro j _
  obtain ⟨ha,hb,hc⟩ := h.launch j
  by_cases he : orientation ((x.b 0).f j) = 1 <;>
    simp [ha,hb,hc,returned,(h.key_data j).1,he]

theorem row_loss (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    {n : ℕ} (hn : n ≤ x.n) (ht : x.t n ≤ 2)
    (D : Finset (Fin (x.b 0).m))
    (hd : ∀ j ∈ D, orientation ((x.b 0).f j) = -1 ∧ 2 ≤ slabPos (x.b 0) 0 j) :
    (∑ j ∈ D, size ((x.b 0).f j)) - (∑ j ∈ D, h.labels.weight (h.key j) n) ≤
    24*C*acoustic (x.b 0)*mass (x.b 0) + residual (x.b 0) := by
  classical
  let P (i : h.book.Key) := i ∈ D.image h.key
  have he (i) (hi : P i) : h.labels.birth i = 0 ∧ h.labels.dir i = -1 ∧ 2 ≤ h.path i 0 0 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨(h.key_data j).1,(h.launch j).2.1.trans (hd j hj).1,
      (hd j hj).2.trans_eq (h.launch j).2.2.symm⟩
  have ha := h.protected_mass sel hc hs hn ht P h.returned
    (fun i hi => ⟨(he i hi).1,(he i hi).2.1⟩) h.return_data
    (fun i hi j hj => by linarith only [(he i hi).2.2,hj.2.2])
  have hb : univ.filter P = D.image h.key := by ext; simp [P]
  have hinj : Set.InjOn h.key ↑D := by
    intro i _ j _ hij
    exact Fin.ext ((h.key_data i).2.symm.trans ((congrArg h.labels.start hij).trans (h.key_data j).2))
  rw [hb,sum_image hinj,sum_image hinj,h.residual_eq] at ha
  simpa only [(fun j => (h.launch j).1)] using ha
end Base
end Glass.Walk12.Chain
