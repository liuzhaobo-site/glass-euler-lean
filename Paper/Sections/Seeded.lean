import Paper.Sections.TrialRun
import Paper.Sections.ActualGeneration

/-! §§8.5,9.2. A slot specifies every initial target mass, with exactly one
target label per generation and cell outside the compensator set. -/
open Finset
open Set (Icc)
namespace Glass.TrialRun

variable {ι κ ν α : Type} {n : ℕ} {H c b : ℝ}

structure Seeded (F : TrialRun ι κ ν α n H) (J : Finset ι) (z : Slot J n α)
    (tag : Fin n → α → ι) : Prop where
  initial : F.Initial J z
  distinct : Function.Injective (Function.uncurry tag)
  covers : ∀ l, l ∉ J ↔ ∃ j i, tag j i = l
  target : ∀ j i, F.a.m (tag j i) 0 = z.2 j i

variable {F : TrialRun ι κ ν α n H} {J : Finset ι} {z : Slot J n α} {tag : Fin n → α → ι}

theorem Seeded.inputs [Fintype ι] [Fintype κ] [Fintype α]
    (hs : F.Seeded J z tag) (hz : z ∈ slotDomain J n α H c b) (p : κ → Option (Fin n))
    (hordinary : ∀ i, p i = none → F.d.m i 0 = 0)
    (hprincipal : ∀ (j : Fin n) i, p i = some j → F.d.m i 0 = b / 4^j.val)
    (hstart : ∀ (j : Fin n) i, p i = some j → ∃ y ∈ Icc (-1:ℝ) 2,
      F.d.X i 0 = dyadic H j.val y)
    (hinj : ∀ j : Fin n, Set.InjOn (fun i => F.d.X i 0) {i | p i = some j})
    (hzero : ∀ r, F.k.m r 0 = 0) :
    GenerationInputs F.a F.d F.k c b n 4 := by
  classical
  let g : ι → Option (Fin n) := fun l =>
    if hl : l ∉ J then some (((hs.covers l).mp hl).choose) else none
  have hg (j : Fin n) (i : α) : g (tag j i) = some j := by
    have hl := (hs.covers (tag j i)).mpr ⟨j,i,rfl⟩
    let h := (hs.covers (tag j i)).mp hl
    obtain ⟨r,hr⟩ := h.choose_spec
    have he : (h.choose,r) = (j,i) := hs.distinct hr
    rw [show g (tag j i) = some h.choose from dite_eq_left hl]
    exact congrArg some (show h.choose = j from congrArg Prod.fst he)
  refine GenerationInputs.of_dyadic g p ?_ ?_ hordinary hprincipal hstart hinj hzero
  · have he : (univ.filter fun l => g l = none) = J := by
      ext l
      by_cases hl : l ∈ J <;> simp [g,hl]
    have hm : (fun l : J => F.a.m l 0) = z.1.2 := congrArg Prod.snd hs.initial
    rw [he,Finset.sum_subtype J (fun _ => Iff.rfl) (fun l => F.a.m l 0)]
    exact (congrArg (fun f : ↥J → ℝ => ∑ i, f i) hm).trans_le hz.1.2.2
  intro j
  have he : (univ.filter fun l => g l = some j) = univ.image (tag j) := by
    ext l
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hl
      have hn : l ∉ J := fun h => by simp [g,h] at hl
      obtain ⟨k,i,rfl⟩ := (hs.covers l).mp hn
      have hkj : k = j := Option.some.inj ((hg k i).symm.trans hl)
      exact ⟨i,by rw [hkj]⟩
    · rintro ⟨i,rfl⟩
      exact hg j i
  have hi : Function.Injective (tag j) := by
    intro x y h
    have hxy : (j,x) = (j,y) := hs.distinct h
    exact congrArg Prod.snd hxy
  rw [he,Finset.sum_image hi.injOn]
  exact (Finset.sum_congr rfl fun i _ => hs.target j i).trans_le (hz.2 j).2

theorem Seeded.realized [Fintype κ] [Fintype ν] [Fintype α]
    (hs : F.Seeded J z tag) (hf : F.update J c b = z) :
    ∀ j i, F.a.m (tag j i) 0 = scaledTarget (F.W j) (generationMass c b j.val) i := by
  intro j i
  rw [hs.target,← hf]
  rfl

end Glass.TrialRun
