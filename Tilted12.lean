import VelocityCoeff12
import SignedRH12
import Next.LinearEntropy
import Next.PhysicalLoss
/-! Momentum conservation supplies the cancellation in the same-family
residual. The true tracked wave contributes only a mesh error, obtained
by using both signs of one linear entropy. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
open Interaction12

def tilted (γ s : ℝ) (p : Triple) := (flux γ (rowGas γ p)) 1 - s*p.2.1

theorem physical_tilt {γ : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p i α s δ, FrontAccuracy γ δ K p i α s →
      |tilted γ s (spaceWave γ i α p)-tilted γ s p| ≤ C*δ*|α| := by
  let D : State →L[ℝ] ℝ := EuclideanSpace.proj 1
  obtain ⟨C,hC,h₁⟩ := physical_loss hg (linear_entropy hg D) hK
  obtain ⟨F,hF,h₂⟩ := physical_loss hg (linear_entropy hg (-D)) hK
  refine ⟨max C F,lt_max_of_lt_left hC,?_⟩
  intro p i α s δ ha
  have hδ : 0 ≤ δ := by
    have h := ha.2.2.2
    split at h
    · exact (abs_nonneg _).trans h
    next hn => exact (le_of_not_ge (fun h' => hn (Or.inl h'))).trans h.1
  have hp := h₁ p i α s δ ha
  have hm := h₂ p i α s δ ha
  let q := spaceWave γ i α p
  change (flux γ (rowGas γ q)) 1-(flux γ (rowGas γ p)) 1-s*(q.2.1-p.2.1) ≤ _ at hp
  change -(flux γ (rowGas γ q)) 1-(-(flux γ (rowGas γ p)) 1)-
    s*(-q.2.1-(-p.2.1)) ≤ _ at hm
  change |tilted γ s q-tilted γ s p| ≤ _
  unfold tilted
  refine abs_le.mpr ⟨?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C F) hδ) (abs_nonneg α)
    linarith only [hm,h]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C F) hδ) (abs_nonneg α)
  linarith only [hp,h]

def fanSpeed (γ : ℝ) (p q : Triple) (i : Fin 3) :=
  signedSpeed γ i (entry q i) (source γ p q i)

theorem fanSpeed_eq (γ : ℝ) (p q : Triple) (i : Fin 3) :
    fanSpeed γ p q i =
    let z := basePoint γ p q i
    let c := acousticC γ z.1 z.2.2 * chi γ (-entry q i)
    if i = 0 then -c else if i = 1 then 0 else c := by
  fin_cases i <;> simp [fanSpeed,basePoint,entry,source,signedSpeed,signedFan]

theorem fanSpeed_reg {γ : ℝ} (hg : 1 < γ) (i : Fin 3) :
    ContDiff ℝ 2 (fun z : Triple × Triple => fanSpeed γ z.1 z.2 i) := by
  have hp := basePoint_reg hg i
  have hr : ContDiff ℝ 2 (fun z : Triple => acousticC γ z.1 z.2.2) := by
    unfold acousticC cOut
    fun_prop
  have hm := (hr.comp hp).mul ((chi_reg hg).comp (entry_reg i).neg)
  simp only [fanSpeed_eq]
  by_cases hi : i = 0
  · simp only [hi,ite_true] at hm ⊢
    exact hm.neg
  by_cases hj : i = 1
  · simp only [hi,hj,ite_false,ite_true]
    exact contDiff_const
  simp only [hi,hj,ite_false]
  exact hm

def piece (γ s : ℝ) (p q : Triple) (i : Fin 3) :=
  velCoeff γ p q i * ((fanSpeed γ p q i-s)*entry q i)

theorem tilted_piece {γ : ℝ} (hg : 1 < γ) (s : ℝ) (p q : Triple) (i : Fin 3) :
    tilted γ s (signedWave γ i (entry q i) (source γ p q i)) -
    tilted γ s (source γ p q i) = piece γ s p q i := by
  let x := source γ p q i
  let y := signedWave γ i (entry q i) x
  have hh := congrArg (fun z : State => z 1) (signedWave_rh hg i (entry q i) x)
  change (flux γ (rowGas γ y)) 1 - (flux γ (rowGas γ x)) 1 =
    fanSpeed γ p q i*(y.2.1-x.2.1) at hh
  have hj : y.2.1-x.2.1 = entry q i * velCoeff γ p q i := velCoeff_jump γ p q i
  change tilted γ s y - tilted γ s x = piece γ s p q i
  unfold tilted piece
  linear_combination hh + (fanSpeed γ p q i-s)*hj

theorem tilted_fan {γ : ℝ} (hg : 1 < γ) (s : ℝ) (p q : Triple) :
    (∑ i, piece γ s p q i) = tilted γ s (signedFan γ p q)-tilted γ s p := by
  rw [Fin.sum_univ_three]
  simp only [← tilted_piece hg]
  simp [source,entry,signedFan]
  <;> ring

theorem tilt_cross {γ : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p p' q q' i α s δ,
      ((FrontAccuracy γ δ K p i α s ∧ p' = spaceWave γ i α p ∧
        signedFan γ p' q' = signedFan γ p q) ∨
       (FrontAccuracy γ δ K (signedFan γ p q) i α s ∧ p' = p ∧
        signedFan γ p' q' = spaceWave γ i α (signedFan γ p q))) →
      |∑ j, (piece γ s p' q' j-piece γ s p q j)| ≤ C*δ*|α| := by
  obtain ⟨C,hC,h⟩ := physical_tilt hg hK
  refine ⟨C,hC,?_⟩
  intro p p' q q' i α s δ ha
  rw [Finset.sum_sub_distrib,tilted_fan hg,tilted_fan hg]
  rcases ha with ⟨ha,hp,hf⟩|⟨ha,hp,hf⟩
  · rw [hf,hp,sub_sub_sub_cancel_left,abs_sub_comm]
    exact h p i α s δ ha
  rw [hf,hp,sub_sub_sub_cancel_right]
  exact h _ i α s δ ha

end Glass.MixedGrid12

