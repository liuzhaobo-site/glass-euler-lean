import SameShock12
import Next.TwoWave
open Set Real
noncomputable section
namespace Glass.Interaction12

theorem cubic_compressive_fan {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) (i : Fin 3) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      ∃ W : ℝ × ℝ × ℝ,
        fanEnd γ p W = spaceWave γ i (-b) (spaceWave γ i (-a) p) ∧
        ‖W-waveSlot i (-(a+b))‖ ≤ C*a*b*(a+b) := by
  obtain ⟨δ,L,hδ,hL,hi⟩ := fan_inverse hg hK
  obtain ⟨d,hd,hs⟩ := small_waves hg hK hδ
  obtain ⟨r,C,hr,hC,h⟩ := compressive_composition hg hK i
  refine ⟨min (δ/2) (min d r),L*C,by positivity,by positivity,?_⟩
  intro p hp a b ha ha' hb hb'
  simp only [le_min_iff] at ha' hb'
  have hpred : ‖waveSlot i (-(a+b))‖ ≤ δ := by
    rw [waveSlot_norm,abs_neg,abs_of_nonneg (add_nonneg ha hb)]
    linarith only [ha'.1,hb'.1]
  have hay : |-a| ≤ d := by rw [abs_neg,abs_of_nonneg ha]; exact ha'.2.1
  have hby : |-b| ≤ d := by rw [abs_neg,abs_of_nonneg hb]; exact hb'.2.1
  obtain ⟨W,hW,herr⟩ := hi p hp _ _ hpred (hs i i p hp (-a) (-b) hay hby)
  have he : fanEnd γ p (waveSlot i (-(a+b))) = spaceWave γ i (-(a+b)) p := by
    fin_cases i <;> simp [fanEnd,waveSlot,spaceWave_zero hg]
  rw [he] at herr
  exact ⟨W,hW,herr.trans ((mul_le_mul_of_nonneg_left (h p hp a b ha ha'.2.2 hb hb'.2.2) hL.le).trans_eq (by ring))⟩
end Glass.Interaction12
