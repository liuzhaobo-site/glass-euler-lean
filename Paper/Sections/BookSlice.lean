import Paper.Sections.BookMotion
import Paper.Sections.BookGeometry

/-! (7.4) with the shapes translated to the actual centers and with
the current masses, which may be smaller than the running maxima. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Glass

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H V : ℝ}
    (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)

def bandsShape (t : ℝ) (n : Labels ι κ ν) (x : ℝ) : ℝ :=
  Sum.elim (Sum.elim (fun l => a.φ l (x-a.X l t)) (fun i => d.φ i (x-d.X i t)))
    (fun r => k.φ r (x-k.X r t)) n

omit [Fintype ι] [Fintype κ] [Fintype ν] in
theorem bandsShape_spec (t : ℝ) (n : Labels ι κ ν) :
    Integrable (bandsShape a d k t n) ∧ (∀ x, 0 ≤ bandsShape a d k t n x) ∧
      (∫ x, bandsShape a d k t n x) = 1 := by
  have hu : (∫ x, bandsShape a d k t n x) = 1 := by
    rcases n with (l|i)|r <;>
      simp only [bandsShape,Sum.elim_inl,Sum.elim_inr,integral_sub_right_eq_self,
        a.prob,d.prob,k.prob]
  refine ⟨integrable_of_integral_eq_one hu,?_,hu⟩
  intro x
  rcases n with (l|i)|r
  · exact a.nonneg l _
  · exact d.nonneg i _
  · exact k.nonneg r _

def SliceColumns (P : CrossingBook ι κ ν) (γ t : ℝ)
    (Z : ℝ → GasMatrix) (M : Labels ι κ ν → GasMatrix) : Prop :=
  FullSplit P.w ∧ (∀ l i, P.D l i = 0 ∨ P.D l i = 1) ∧
    ∃ p : ι → ι → ℝ, (∀ l j, p l j ∈ Icc (0:ℝ) 1) ∧
    (∀ l, M (la l) = principalColumn γ (-1) Z p (fun j => a.m j t)
      (fun j x => a.φ j (x-a.X j t)) l) ∧
    (∀ i, M (ld i) = ordinaryColumn Z (fun x => d.φ i (x-d.X i t))
        (gasGenerator γ (-1) 0 (-1)) ∨
      (P.w i = 0 ∧ M (ld i) = principalColumn γ 1 Z (fun i j => if i = j then 1 else 0)
        (fun j => d.m j t) (fun j x => d.φ j (x-d.X j t)) i)) ∧
    ∀ r, M (lk r) = ordinaryColumn Z (fun x => k.φ r (x-k.X r t)) (gasGenerator γ 0 (-1) 0)

variable {a d k} {P : CrossingBook ι κ ν} {γ t : ℝ}
    {Z : ℝ → GasMatrix} {M : Labels ι κ ν → GasMatrix}

theorem SliceColumns.columns (hs : SliceColumns a d k P γ t Z M)
    (hg : 1 < γ) (ht : t ∈ Icc 0 H) (hb : bandsMass a d k t ≤ 2*V) :
    P.Columns γ V Z M := by
  obtain ⟨hw,hf,p,hp,hl,hi,hk⟩ := hs
  have hshape := bandsShape_spec a d k t
  refine CrossingBook.Columns.of_integrals hg hw hf p (fun j => a.m j t) (fun j => d.m j t)
    (bandsShape a d k t) hp (fun j => a.pos j t ht) ?_ (fun j => d.pos j t ht) ?_
    (fun n => (hshape n).1) (fun n => (hshape n).2.1) (fun n => (hshape n).2.2) hl hi hk
  · have h := a.label_total ht
    simp only [TrialBand.label_mass] at h
    unfold bandsMass at hb
    linarith only [h,hb,d.nonneg_total ht,k.nonneg_total ht]
  · have h := d.label_total ht
    simp only [TrialBand.label_mass] at h
    unfold bandsMass at hb
    linarith only [h,hb,a.nonneg_total ht,k.nonneg_total ht]

end Glass
