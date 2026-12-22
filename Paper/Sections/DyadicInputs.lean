import Paper.Sections.DyadicTableEmbed
import Paper.Sections.Seeded

/-! §9. A dyadic label fixes the d-generation independently of the
slot. The partial inverse leaves all ordinary labels unclassified. -/
noncomputable section
open Finset
namespace Glass.DyadicLabel

variable {ι κ ν : Type} {N n : ℕ} {H c b : ℝ} (e : DyadicLabel N n ↪ κ)

def generation (i : κ) : Option (Fin (n+1)) :=
  (Function.partialInv e i).map level

theorem generation_label (a : DyadicLabel N n) :
    generation e (e a) = some (level a) := by
  rw [generation,Function.partialInv_left e.injective]
  rfl

theorem generation_iff (i : κ) (j : Fin (n+1)) :
    generation e i = some j ↔ ∃ a, e a = i ∧ level a = j := by
  constructor
  · intro h
    rw [generation,Option.map_eq_some_iff] at h
    obtain ⟨a,ha,hj⟩ := h
    exact ⟨a,(e.injective.isPartialInv a i).mp ha,hj⟩
  rintro ⟨a,rfl,rfl⟩
  exact generation_label e a

theorem generation_none (i : κ) : generation e i = none ↔ i ∉ principals e := by
  constructor
  · intro hi hm
    obtain ⟨a,_,rfl⟩ := mem_map.mp hm
    rw [generation_label] at hi
    contradiction
  intro hi
  cases h : generation e i with
  | none => rfl
  | some j =>
    obtain ⟨a,hx,_⟩ := (generation_iff e i j).mp h
    exact (hi (mem_map.mpr ⟨a,mem_univ _,hx⟩)).elim

theorem inputs [Fintype ι] [Fintype κ] {F : MeshRun ι κ ν N n H} {J : Finset ι}
    {z : Slot J (n+1) (Fin (10*N))} {tag : CellTag ι N n}
    (hs : ∀ a, F.d.X (e a) 0 = start H a)
    (hm : ∀ a, F.d.m (e a) 0 = mass b a)
    (ho : ∀ i ∉ principals e, F.d.m i 0 = 0)
    (hk : ∀ r, F.k.m r 0 = 0)
    (hsSeed : F.Seeded J z tag) (hz : z ∈ slotDomain J (n+1) (Fin (10*N)) H c b) :
    GenerationInputs F.a F.d F.k c b (n+1) 4 := by
  refine hsSeed.inputs hz (generation e)
    (fun i h => ho i ((generation_none e i).mp h)) ?_ ?_ ?_ hk
  · intro j i h
    obtain ⟨a,rfl,rfl⟩ := (generation_iff e i j).mp h
    exact hm a
  · intro j i h
    obtain ⟨a,rfl,rfl⟩ := (generation_iff e i j).mp h
    rw [hs]
    exact start_site H a
  intro j i hi k hk' he
  obtain ⟨a,rfl,_⟩ := (generation_iff e i j).mp hi
  obtain ⟨d,rfl,_⟩ := (generation_iff e k j).mp hk'
  exact congrArg e (start_injective H (((hs a).symm.trans he).trans (hs d)))

end Glass.DyadicLabel
