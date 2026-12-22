import Paper.Sections.EntryAlong
import Paper.Sections.CellCorrection
import Paper.Sections.FirstPassed
import Paper.Sections.EntryCost

/-! §9.1. Leaves that never enter count zero. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

open scoped NNReal

variable {σ : Type} [Fintype σ] [Nonempty σ] {L : ℕ} {D : σ → ℝ → ℝ}
    {H₀ φ : ℝ → ℝ} {a : TrialBand (Fin L) .a H} {w t y : ℝ} {j : ℕ}

def entryLeaf (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w : ℝ)
    (inside : Fin L → ℝ → Prop) (l : Fin L) :=
  let p := groupWeight H₀ w (fun i => a.X i 0)
  if Entered p inside l H then a.m l (firstEntry H p inside l) else 0

theorem entryLeaf_nonneg {inside : Fin L → ℝ → Prop}
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) inside) (l : Fin L) :
    0 ≤ entryLeaf a H₀ w inside l := by
  unfold entryLeaf
  dsimp only
  split
  · rename_i h
    exact a.pos l _ (he.first_least (right_mem_Icc.mpr he.nonneg) h).1.1
  · exact le_rfl

theorem entryLeaf_bound {inside : Fin L → ℝ → Prop}
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) inside)
    (hm : ∀ l s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → a.m l t ≤ 2*a.m l s)
    (ht : t ∈ Icc 0 H) {l : Fin L}
    (hi : Entered (groupWeight H₀ w (fun i => a.X i 0)) inside l t) :
    a.m l t ≤ 2*entryLeaf a H₀ w inside l := by
  have hl := he.first_least ht hi
  have hfinal := he.entered_later ht (right_mem_Icc.mpr he.nonneg) ht.2 hi
  simpa only [entryLeaf,ite_eq_left hfinal] using hm l _ t hl.1.1 ht (hl.2 ⟨ht,hi⟩)

theorem entryLeaf_pair (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0))
      (waveInside D H j a.X))
    (hm : ∀ l s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → a.m l t ≤ 2*a.m l s)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (hsmall : w ≤ (1/(2:ℝ)^j)/8) (hs : SharedSpeed a H₀ w)
    {i : σ} (hstart : D i 0 = dyadic H j y) (ht : t ∈ chargeTimes j H y w (D i))
    {l m : Fin L}
    (hpair : samplePair H₀ φ w (orderedGap (fun i => a.X i 0)) a.X a.m y t l m ≠ 0) :
    let g := entryClass H (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X)
    let B := entryLeaf a H₀ w (waveInside D H j a.X)
    g l = g m ∧ a.m l t ≤ 2*B l ∧ a.m m t ≤ 2*B m := by
  obtain ⟨ht',hsite⟩ := mem_chargeTimes_iff.mp ht
  unfold samplePair at hpair
  split at hpair
  · rename_i hlt
    have hin := wave_entered_of_cost (H₀ := H₀) (X := a.X) (l := l) hφ hw hsmall
      hstart hsite hpair (fun z hp => (a.group_distance hc hw ht' hs.1 hs.2.1 hp (hs.2.2 l z)).trans
        (by linarith))
    have hp : 0 < groupWeight H₀ w (fun i => a.X i 0) t l m := by
      by_contra hzero
      have hder := (group_cross_zero hc hw hzero).2
      simp only [groupWeight,cutArray,ite_eq_right hlt.ne] at hder
      exact hpair (by rw [hder,abs_zero,mul_zero,zero_mul])
    exact ⟨(he.contributing_pair ht' hin hp).1,entryLeaf_bound he hm ht' hin,
      entryLeaf_bound he hm ht' (he.entered_same ht' hin hp)⟩
  · exact (hpair rfl).elim

end Glass
