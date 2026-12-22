import Paper.Sections.LeafAttach

/-! §§8.4–8.5. Permutations transport the entire slot domain, including
the compensator simplex. The target masses keep their cell numbers. -/
noncomputable section
open Set
open scoped Classical
namespace Glass.LeafTable

variable {ι α : Type} {n : ℕ} {H c b : ℝ}

def preSlots (J : Finset ι) (σ : Equiv.Perm ι) := J.map σ.symm.toEmbedding

theorem preSlots_mem (J : Finset ι) (σ : Equiv.Perm ι) (l : ι) :
    l ∈ preSlots J σ ↔ σ l ∈ J := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp h
    simpa using hk
  · intro h
    exact Finset.mem_map.mpr ⟨σ l,h,σ.symm_apply_apply _⟩

def payIndex (J : Finset ι) (σ : Equiv.Perm ι) : ↥(preSlots J σ) ≃ ↥J where
  toFun l := ⟨σ l,(preSlots_mem J σ _).mp l.property⟩
  invFun l := ⟨σ.symm l,(preSlots_mem J σ _).mpr (by simp)⟩
  left_inv _ := Subtype.ext (σ.symm_apply_apply _)
  right_inv _ := Subtype.ext (σ.apply_symm_apply _)

def permute (J : Finset ι) (σ : Equiv.Perm ι) :
    Slot J n α ≃ₜ Slot (preSlots J σ) n α :=
  ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) σ).symm.prodCongr
    (Homeomorph.piCongrLeft (Y := fun _ => ℝ) (payIndex J σ)).symm).prodCongr
    (Homeomorph.refl _)

theorem permute_apply (J : Finset ι) (σ : Equiv.Perm ι) (z : Slot J n α) :
    permute J σ z = ((z.1.1 ∘ σ, z.1.2 ∘ payIndex J σ),z.2) := rfl

theorem permute_mem [Fintype α] {J : Finset ι} (σ : Equiv.Perm ι) (z : Slot J n α) :
    permute J σ z ∈ slotDomain (preSlots J σ) n α H c b ↔ z ∈ slotDomain J n α H c b := by
  rw [permute_apply]
  change (((_ ≤ (z.1.1 ∘ σ) ∧ (z.1.1 ∘ σ) ≤ _) ∧
    (∀ i, 0 ≤ z.1.2 (payIndex J σ i)) ∧ (∑ i, z.1.2 (payIndex J σ i)) ≤ _) ∧
    z.2 ∈ targetDomain n α c b) ↔ _
  rw [(payIndex J σ).sum_comp (z.1.2)]
  refine and_congr (and_congr ?_ (and_congr ((payIndex J σ).surjective.forall (p := fun i => 0 ≤ z.1.2 i)).symm Iff.rfl)) Iff.rfl
  exact and_congr (σ.surjective.forall (p := fun i => -2*H ≤ z.1.1 i)).symm
    (σ.surjective.forall (p := fun i => z.1.1 i ≤ 2*H)).symm

def permuteDomain [Fintype α] (J : Finset ι) (σ : Equiv.Perm ι) :
    ↥(slotDomain J n α H c b) ≃ₜ ↥(slotDomain (preSlots J σ) n α H c b) :=
  (permute J σ).subtype fun z => (permute_mem σ z).symm

end Glass.LeafTable

