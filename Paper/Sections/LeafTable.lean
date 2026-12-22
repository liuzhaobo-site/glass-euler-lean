import Paper.Sections.SweptCount

/-! §§7.2, 8.5, 9. The full finite set of target and compensating a leaves.
The numbering is fixed for all inputs. Sorting by position uses a
separate permutation at the point where it is needed. -/
noncomputable section
open Set
open scoped Classical
namespace Glass
namespace LeafTable

abbrev Target (N n : ℕ) := Fin (n+1) × Fin (10*N)
abbrev Comp (H : ℝ) (N : ℕ) := Fin (10*N) × Fin ⌈H / meshWidth 0 N⌉₊
abbrev Address (H : ℝ) (N n : ℕ) := Target N n ⊕ Comp H N
abbrev count (H : ℝ) (N n : ℕ) := Fintype.card (Address H N n)

variable (H : ℝ) (N n : ℕ)

def index : Address H N n ≃ Fin (count H N n) := Fintype.equivFin _

def tag : CellTag (Fin (count H N n)) N n :=
  fun j i => index H N n (.inl (j,i))

def comp : Comp H N ↪ Fin (count H N n) :=
  ⟨fun x => index H N n (.inr x),fun _ _ h => Sum.inr.inj ((index H N n).injective h)⟩

def slots := Finset.univ.map (comp H N n)

theorem comp_mem (x : Comp H N) : comp H N n x ∈ slots H N n :=
  Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩

theorem tag_injective : Function.Injective (Function.uncurry (tag H N n)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact Sum.inl.inj ((index H N n).injective h)

theorem covers (l : Fin (count H N n)) :
    l ∉ slots H N n ↔ ∃ j i, tag H N n j i = l := by
  constructor
  · intro hl
    obtain ⟨⟨j,i⟩|x,rfl⟩ := (index H N n).surjective l
    · exact ⟨j,i,rfl⟩
    · exact False.elim (hl (comp_mem H N n x))
  rintro ⟨j,i,rfl⟩ h
  obtain ⟨x,_,he⟩ := Finset.mem_map.mp h
  have : (Sum.inr x : Address H N n) = Sum.inl (j,i) := (index H N n).injective he
  cases this

def compEquiv : Comp H N ≃ ↥(slots H N n) :=
  Equiv.ofBijective (fun x => ⟨comp H N n x,comp_mem H N n x⟩) (by
    constructor
    · intro x y h
      exact (comp H N n).injective (congrArg Subtype.val h)
    · rintro ⟨l,h⟩
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h
      exact ⟨x,rfl⟩)

abbrev Input := Slot (slots H N n) (n+1) (Fin (10*N))

def mass (z : Input H N n) (l : Fin (count H N n)) : ℝ :=
  Sum.elim (fun x : Target N n => z.2 x.1 x.2)
    (fun x => z.1.2 (compEquiv H N n x)) ((index H N n).symm l)

theorem mass_target (z : Input H N n) (j i) :
    mass H N n z (tag H N n j i) = z.2 j i := by
  simp [mass,tag]


theorem mass_comp (z : Input H N n) (x : ↥(slots H N n)) :
    mass H N n z x = z.1.2 x := by
  obtain ⟨a,rfl⟩ := (compEquiv H N n).surjective x
  change mass H N n z (index H N n (.inr a)) = _
  simp [mass]

theorem continuous_mass : Continuous (mass H N n) := by
  apply continuous_pi
  intro l
  obtain ⟨⟨j,i⟩|x,rfl⟩ := (index H N n).surjective l
  · simp only [mass,Equiv.symm_apply_apply,Sum.elim_inl]
    fun_prop
  · simp only [mass,Equiv.symm_apply_apply,Sum.elim_inr]
    fun_prop

theorem mass_nonneg {z : Input H N n} {c b : ℝ}
    (hz : z ∈ slotDomain (slots H N n) (n+1) (Fin (10*N)) H c b)
    (l : Fin (count H N n)) : 0 ≤ mass H N n z l := by
  obtain ⟨⟨j,i⟩|x,rfl⟩ := (index H N n).surjective l
  · simpa [mass] using (hz.2 j).1 i
  · simpa [mass] using hz.1.2.1 (compEquiv H N n x)

theorem seeded {κ ν : Type} (F : MeshRun (Fin (count H N n)) κ ν N n H)
    (z : Input H N n)
    (hx : ∀ l, F.a.X l 0 = z.1.1 l)
    (hm : ∀ l, F.a.m l 0 = mass H N n z l) :
    F.Seeded (slots H N n) z (tag H N n) := by
  refine ⟨?_,tag_injective H N n,covers H N n,fun j i =>
    (hm _).trans (mass_target H N n z j i)⟩
  exact Prod.ext (funext hx) (funext fun x => (hm _).trans (mass_comp H N n z x))

end LeafTable
end Glass

