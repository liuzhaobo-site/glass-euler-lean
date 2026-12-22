import Paper.Sections.CellVisits
import Paper.Sections.CellCost

/-! Sum the cost over arbitrary maximizing times. The bound on each mass is
needed only for pairs contributing at those times. This permits first-entry
bounds even if the masses before entry are much larger. -/
noncomputable section
open Set Real Finset
namespace Glass
variable {ι κ G : Type*} [Fintype ι] [Fintype κ] [Fintype G] [DecidableEq G]

def entryMass (g : ι → G) (B : ι → ℝ) (k : G) :=
  ∑ i, if g i = k then B i else 0

theorem entry_squares (g : ι → G) (B : ι → ℝ) (C : ℝ) :
    (∑ i, ∑ j, if g i = g j then C * B i * B j else 0) =
      C * ∑ k, (entryMass g B k)^2 := by
  have hid (i j : ι) :
      (if g i = g j then C * B i * B j else 0) =
      ∑ k : G, C * (if g i = k then B i else 0) * (if g j = k then B j else 0) := by
    simp [mul_ite,ite_mul,eq_comm]
  simp_rw [hid]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  simp only [entryMass,sq,mul_sum,sum_mul,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

variable [LinearOrder ι] {H₀ φ : ℝ → ℝ}

/-- The constant precedes all finite sets, the mesh size, gaps and masses. -/
theorem pair_sample (hc : IsCutProfile H₀) (hf : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ H gap : ℝ,
    ∀ {κ : Type*} [Fintype κ] (y : κ → ℝ), (∀ i j, i ≠ j → w ≤ |y i - y j|) →
    ∀ Y : ℝ → ℝ, LipschitzOnWith 2 Y (Icc 0 H) →
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ T : κ → ℝ, (∀ i, T i ∈ Icc 0 H) →
      (∑ i, w * (A*B*|deriv (cutWeight H₀ w gap) (T i)| * φ ((Y (T i)-y i)/w)))
        ≤ C * A * B := by
  obtain ⟨C,hC,h⟩ := cell_pair_bound hc hf
  refine ⟨C,hC,?_⟩
  intro w hw hw' H gap κ inst y hy Y hY A B hA hB T ht
  have hb := h w hw hw' H gap y hy Y hY A B hA hB (fun _ => A) (fun _ => B)
    (fun _ _ => ⟨hA,le_rfl⟩) (fun _ _ => ⟨hB,le_rfl⟩) (fun i => {T i})
    (fun i => singleton_nonempty _) (fun i => singleton_subset_iff.mpr (ht i))
  simpa using hb

def samplePair (H₀ φ : ℝ → ℝ) (w : ℝ) (gap : ι → ι → ℝ)
    (X m : ι → ℝ → ℝ) (y t : ℝ) (i j : ι) : ℝ :=
  if i < j then m i t*m j t*|deriv (cutWeight H₀ w (gap i j)) t| *
    φ ((X i t-y)/w) else 0

theorem entry_sample (hc : IsCutProfile H₀) (hf : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ H : ℝ,
    ∀ {ι κ G : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [Fintype G] [DecidableEq G]
      (y : κ → ℝ), (∀ i j, i ≠ j → w ≤ |y i - y j|) →
    ∀ (X m : ι → ℝ → ℝ) (gap : ι → ι → ℝ) (g : ι → G) (B : ι → ℝ) (T : κ → ℝ),
    (∀ i, LipschitzOnWith 2 (X i) (Icc 0 H)) → (∀ i, 0 ≤ B i) → (∀ k, T k ∈ Icc 0 H) →
    (∀ k i j, samplePair H₀ φ w gap X m (y k) (T k) i j ≠ 0 →
      g i = g j ∧ m i (T k) ∈ Icc 0 (B i) ∧ m j (T k) ∈ Icc 0 (B j)) →
    (∑ k, w * ∑ i, ∑ j, samplePair H₀ φ w gap X m (y k) (T k) i j) ≤
      C * ∑ u, (entryMass g B u)^2 := by
  obtain ⟨C,hC,h⟩ := pair_sample hc hf
  refine ⟨C,hC,?_⟩
  intro w hw hw' H ι κ G i₁ i₂ i₃ i₄ i₅ y hy X m gap g B T hX hB hT hactive
  rw [← entry_squares]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases he : g i = g j
  · rw [ite_eq_left he]
    apply le_trans _ (h w hw hw' H (gap i j) y hy (X i) (hX i) (B i) (B j) (hB i) (hB j) T hT)
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ hw.le
    by_cases hn : samplePair H₀ φ w gap X m (y k) (T k) i j = 0
    · rw [hn]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hB i) (hB j)) (abs_nonneg _)) (hf.nonneg _)
    obtain ⟨_,hi,hj⟩ := hactive k i j hn
    have hij : i < j := by
      by_contra hh
      exact hn (ite_eq_right hh)
    rw [samplePair,ite_eq_left hij]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hi.2 hj.2 hj.1 (hB i)) (abs_nonneg _)) (hf.nonneg _)
  rw [ite_eq_right he]
  apply le_of_eq
  apply sum_eq_zero
  intro k _
  exact mul_eq_zero_of_right _ (not_ne_iff.mp fun hn => he (hactive k i j hn).1)

end Glass

