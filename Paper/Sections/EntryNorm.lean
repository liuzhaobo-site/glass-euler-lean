import Paper.Sections.EntrySquare
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! §9.1. Bounding the norm of the entry masses by their total.
In generation zero the first entry is at the initial time. -/
open Set
open scoped NNReal
namespace Glass

variable {γ H : ℝ}

section
variable {L : ℕ} {a : TrialBand (Fin L) .a H} {w : ℝ} {H₀ : ℝ → ℝ}
    {σ : Type} [Fintype σ] [Nonempty σ] {D : σ → ℝ → ℝ} {j : ℕ}

theorem entry_square_le {B : ℝ}
    (he : EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X))
    (hb : (∑ l, entryLeaf a H₀ w (waveInside D H j a.X) l) ≤ B) :
    entrySquare D a H₀ w j ≤ B^2 := by
  let g := entryClass H (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H j a.X)
  let m := entryLeaf a H₀ w (waveInside D H j a.X)
  have hsum : ∑ u, entryMass g m u = ∑ l, m l := by
    unfold entryMass
    rw [Finset.sum_comm]
    simp
  have hp (u) (_ : u ∈ Finset.univ) : 0 ≤ entryMass g m u :=
    Finset.sum_nonneg fun l _ => by split; exact entryLeaf_nonneg he l; exact le_rfl
  exact (Finset.sum_sq_le_sq_sum_of_nonneg hp).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg hp) (hsum.trans_le hb) 2)

private theorem entry_system_zero (hH : 0 ≤ H) (hc : IsCutProfile H₀) (hw : 0 < w)
    (D : σ → ℝ → ℝ) (a : TrialBand (Fin L) .a H) :
    EntrySystem H (groupWeight H₀ w (fun i => a.X i 0)) (waveInside D H 0 a.X) := by
  apply group_entry_system hH hc hw
  · intro i
    simp only [waveInside,true_or,and_true]
    exact (isClosed_Icc : IsClosed (Icc (0:ℝ) H))
  · exact fun _ _ _ _ _ _ _ => Or.inl rfl

theorem entry_leaf_zero (hH : 0 ≤ H) (hc : IsCutProfile H₀) (hw : 0 < w)
    (D : σ → ℝ → ℝ) (a : TrialBand (Fin L) .a H) (l : Fin L) :
    entryLeaf a H₀ w (waveInside D H 0 a.X) l = a.m l 0 := by
  let p := groupWeight H₀ w (fun i => a.X i 0)
  let inside := waveInside D H 0 a.X
  have he : EntrySystem H p inside := entry_system_zero hH hc hw D a
  have hall (t) : Entered p inside l t := fun _ _ => Or.inl rfl
  have hf := he.first_least (left_mem_Icc.mpr hH) (hall 0)
  have hz : firstEntry H p inside l = 0 :=
    le_antisymm (hf.2 ⟨left_mem_Icc.mpr hH,hall 0⟩) hf.1.1.1
  unfold entryLeaf
  dsimp only
  split
  · exact congrArg (a.m l) hz
  · rename_i hn
    exact (hn (hall H)).elim

theorem entry_square_zero {κ ν : Type} [Fintype κ] [Fintype ν]
    {d : TrialBand κ .d H} {k : TrialBand ν .k H} {c b : ℝ} {n N : ℕ}
    (hH : 0 ≤ H) (hc : IsCutProfile H₀) (hw : 0 < w) (hb : 0 ≤ b)
    (hi : GenerationInputs a d k c b n N) (D : σ → ℝ → ℝ) :
    entrySquare D a H₀ w 0 ≤ (3 * generationMass c b 0)^2 := by
  apply entry_square_le (entry_system_zero hH hc hw D a)
  simp_rw [entry_leaf_zero hH hc hw]
  simpa [TrialBand.total,runningMass] using (hi.acoustic hb).1

end

theorem entry_square_volume (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν σ : Type} [Fintype κ] [Fintype ν] [Fintype σ] [Nonempty σ] {L N n : ℕ}
      {F : MeshRun (Fin L) κ ν N n H} {D : σ → ℝ → ℝ} {K : σ → ℝ≥0}
      {H₀ : ℝ → ℝ} {w : ℝ},
      F.Valid γ (reference γ) c b → IsCutProfile H₀ → 0 < w →
      (∀ i, LipschitzOnWith (K i) (D i) (Icc 0 H)) →
      (∀ i, AcousticBand H 1 (D i)) → ∀ j : ℕ,
      entrySquare D F.a H₀ w j ≤ (2 * bandsMass F.a F.d F.k 0)^2 := by
  obtain ⟨ε,hε,hm⟩ := entry_mass_control hg hH
  refine ⟨ε,hε,?_⟩
  intro b hb c hc κ ν σ _ _ _ _ L N n F D K H₀ w hv hp hw hD hd j
  have he := wave_entry_system (j := j) hH hp hw hD hd F.a.lip hv.vel
  have ht := left_mem_Icc.mpr hH
  apply entry_square_le he
  calc
    _ ≤ ∑ l, 2 * F.a.m l 0 := by
      refine Finset.sum_le_sum fun l _ => ?_
      unfold entryLeaf
      dsimp only
      split
      · rename_i hin
        have hs := (he.first_least (right_mem_Icc.mpr hH) hin).1.1
        exact hm b hb c hc hv l _ _ ht hs hs.1
      · exact mul_nonneg (by norm_num) (F.a.pos l 0 ht)
    _ = 2 * F.a.total 0 := by simp [TrialBand.total,runningMass,Finset.mul_sum]
    _ ≤ _ := by
      unfold bandsMass
      linarith only [F.d.nonneg_total ht,F.k.nonneg_total ht]

end Glass
