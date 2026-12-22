import Paper.Sections.SlotPermutation
import Paper.Sections.SortDomain

/-! §§8.4–9.2. Compute in sorted coordinates and return the update in
the original labelling. All permutations are allowed at a tie. -/
noncomputable section
open Set
open scoped Classical
namespace Glass.LeafTable

abbrev Order (H : ℝ) (N n : ℕ) := Equiv.Perm (Fin (count H N n))

variable {H c b γ : ℝ} {N n : ℕ} {κ : Type} [Fintype κ]

abbrev Branch (c b : ℝ) (σ : Order H N n) := ↥(chamber (c := c) (b := b) σ)

def sortedTag (σ : Order H N n) : CellTag (Fin (count H N n)) N n :=
  fun j u => σ.symm (tag H N n j u)

def sortedSlot (σ : Order H N n) (z : Input H N n) :=
  permute (slots H N n) σ z

omit [Fintype κ] in
theorem sorted_seed (σ : Order H N n) (z : Input H N n) (F : Run H N n κ)
    (hX : ∀ l, F.a.X l 0 = z.1.1 (σ l))
    (hm : ∀ l, F.a.m l 0 = mass H N n z (σ l)) :
    F.Seeded (preSlots (slots H N n) σ) (sortedSlot σ z) (sortedTag σ) := by
  refine ⟨Prod.ext (funext hX) (funext fun l =>
    (hm _).trans (mass_comp H N n z (payIndex (slots H N n) σ l))),?_,?_,?_⟩
  · intro i j h
    exact tag_injective H N n (σ.symm.injective h)
  · intro l
    rw [preSlots_mem,covers]
    simp only [sortedTag,Equiv.symm_apply_eq]
  · intro j u
    rw [hm,sortedTag,Equiv.apply_symm_apply,mass_target]
    rfl

def step (c b : ℝ) (σ : Order H N n) (F : Run H N n κ) : Input H N n :=
  (permute (slots H N n) σ).symm (F.update (preSlots (slots H N n) σ) c b)

theorem step_fixed (σ : Order H N n) (z : Input H N n) (F : Run H N n κ) :
    step c b σ F = z ↔
      F.update (preSlots (slots H N n) σ) c b = sortedSlot σ z :=
  (permute (slots H N n) σ).symm_apply_eq

theorem step_mem (σ : Order H N n) (F : Run H N n κ) :
    step c b σ F ∈ slotDomain (slots H N n) (n+1) (Fin (10*N)) H c b ↔
      F.update (preSlots (slots H N n) σ) c b ∈
        slotDomain (preSlots (slots H N n) σ) (n+1) (Fin (10*N)) H c b := by
  rw [← permute_mem σ,step,Homeomorph.apply_symm_apply]

abbrev SortedFamily (H c b : ℝ) (N n : ℕ) (κ : Type) :=
  ∀ σ : Order H N n, Branch c b σ → Run H N n κ

def Agrees (F : SortedFamily H c b N n κ) : Prop :=
  ∀ σ ρ x (h : x ∈ chamber σ) (k : x ∈ chamber ρ),
    step c b σ (F σ ⟨x,h⟩) = step c b ρ (F ρ ⟨x,k⟩) ∧
      (F σ ⟨x,h⟩).U = (F ρ ⟨x,k⟩).U

theorem glue_update (hg : 1 < γ) (hH : 2 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ : Type} [Fintype κ] {N n : ℕ} (F : SortedFamily H c b N n κ),
      (∀ σ, TrialRun.Regular (F σ) (preSlots (slots H N n) σ)) →
      (∀ σ x, (F σ x).Valid γ (reference γ) c b) →
      Agrees F →
      ∃ f : Domain H c b N n → ↥(slotDomain (slots H N n) (n+1) (Fin (10*N)) H c b),
        Continuous f ∧ ∀ σ x (h : x ∈ chamber σ),
          (f x).val = step c b σ (F σ ⟨x,h⟩) := by
  obtain ⟨ε,hε,hu⟩ := trial_update hg (show reference γ 1 = 0 from rfl) hH
  refine ⟨ε,hε,?_⟩
  intro b hb c hc κ _ N n F hr hv he
  have hs (σ) := hu b hb c hc (hr σ) (hv σ)
  let f := fun σ (x : Branch c b σ) => step c b σ (F σ x)
  have hf (σ : Order H N n) : Continuous (f σ) :=
    (permute (slots H N n) σ).symm.continuous.comp (hs σ).1
  obtain ⟨g,hg',hrep⟩ := glue_chamber_subtype f hf (fun σ ρ x h k => (he σ ρ x h k).1)
  have hm (x) : g x ∈ slotDomain (slots H N n) (n+1) (Fin (10*N)) H c b := by
    rw [hrep _ _ (chamber_mem_sort x)]
    exact (step_mem _ _).mpr ((hs _).2 _)
  exact ⟨fun x => ⟨g x,hm x⟩,hg'.subtype_mk _,hrep⟩

end Glass.LeafTable

