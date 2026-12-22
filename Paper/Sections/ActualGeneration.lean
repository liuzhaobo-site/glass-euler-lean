import Paper.Sections.GenerationInputs
import Paper.Sections.DyadicCount
import Paper.Sections.ScaleTarget

/-! §9. Recover the initial budgets from the scaled target update and the
actual dyadic starts. Within each generation a cell is used at most once. -/
open Set Finset
namespace Glass

variable {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
    {H c b : ℝ} {n : ℕ} {a : TrialBand ι .a H} {d : TrialBand κ .d H}
    {k : TrialBand ν .k H}

omit [Fintype ν] in
theorem GenerationInputs.of_dyadic (g : ι → Option (Fin n)) (p : κ → Option (Fin n))
    (hcomp : (∑ l with g l = none, a.m l 0) ≤ generationMass c b 0)
    (htarget : ∀ j : Fin n, (∑ l with g l = some j, a.m l 0) ≤ generationMass c b j.val)
    (hordinary : ∀ i, p i = none → d.m i 0 = 0)
    (hprincipal : ∀ (j : Fin n) i, p i = some j → d.m i 0 = b / 4^j.val)
    (hstart : ∀ (j : Fin n) i, p i = some j → ∃ y ∈ Icc (-1:ℝ) 2,
      d.X i 0 = dyadic H j.val y)
    (hinj : ∀ j : Fin n, Set.InjOn (fun i => d.X i 0) {i | p i = some j})
    (hzero : ∀ r, k.m r 0 = 0) :
    GenerationInputs a d k c b n 4 := by
  refine ⟨hzero,g,p,hcomp,htarget,hordinary,hprincipal,?_⟩
  intro j
  apply dyadic_count _ (Y := fun i => d.X i 0) H j.val
  · exact fun i hi => hstart j i (mem_filter.mp hi).2
  exact (hinj j).mono (fun i hi => (mem_filter.mp hi).2)

/-- The cell map may repeat across generations. Its value on a compensator
is unused, and the ordinary d centers have no dyadic constraint. -/
structure ActualGeneration (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H) (c b : ℝ) (g : ι → Option (Fin n)) (p : κ → Option (Fin n))
    (cell : ι → α) (W : Fin n → α → ℝ) : Prop where
  comp : (∑ l with g l = none, a.m l 0) ≤ generationMass c b 0
  weight : ∀ j i, 0 ≤ W j i
  distinct : ∀ j : Fin n, Set.InjOn cell {l | g l = some j}
  target : ∀ (j : Fin n) l, g l = some j →
    a.m l 0 = scaledTarget (W j) (generationMass c b j.val) (cell l)
  ordinary : ∀ i, p i = none → d.m i 0 = 0
  principal : ∀ (j : Fin n) i, p i = some j → d.m i 0 = b / 4^j.val
  start : ∀ (j : Fin n) i, p i = some j → ∃ y ∈ Icc (-1:ℝ) 2,
    d.X i 0 = dyadic H j.val y
  inj : ∀ j : Fin n, Set.InjOn (fun i => d.X i 0) {i | p i = some j}
  zero : ∀ r, k.m r 0 = 0

variable {g : ι → Option (Fin n)} {p : κ → Option (Fin n)}
    {cell : ι → α} {W : Fin n → α → ℝ}

omit [Fintype ν] in
theorem ActualGeneration.inputs (h : ActualGeneration a d k c b g p cell W) (hb : 0 ≤ b) :
    GenerationInputs a d k c b n 4 := by
  classical
  refine GenerationInputs.of_dyadic g p h.comp ?_ h.ordinary h.principal h.start h.inj h.zero
  intro j
  have hm : 0 ≤ generationMass c b j.val := by unfold generationMass; positivity
  have hi : Set.InjOn cell ↑(univ.filter fun l => g l = some j) :=
    (h.distinct j).mono (fun l hl => (mem_filter.mp hl).2)
  apply le_trans (b := ∑ i, scaledTarget (W j) (generationMass c b j.val) i)
  · apply sum_le_sum_of_injOn cell hi (subset_univ _)
    · exact fun l hl => (h.target j l (mem_filter.mp hl).2).le
    intro i _ _
    rcases hm.eq_or_lt with he|hp
    · simp [← he,scaledTarget]
    exact scaledTarget_nonneg hp (h.weight j) i
  rcases hm.eq_or_lt with he|hp
  · simp [← he,scaledTarget]
  exact scaledTarget_sum hp (W j)

theorem ActualGeneration.bounds (h : ActualGeneration a d k c b g p cell W)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : c ≤ 1) :
    a.total 0 ≤ 3*generationMass c b 0 ∧ bandsMass a d k 0 ≤ 11*b := by
  have hu := (h.inputs hb.1).bounds hb hc
  norm_num at hu
  exact hu

end Glass
