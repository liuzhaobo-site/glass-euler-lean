import CubicFan12
import FanInjective12
import Next.EventSolver
open Set Real
noncomputable section
namespace Glass.Interaction12

/-- The actual finite-event solver inherits the cubic same-family error.
This covers an exact physical fan and a simplified solver with an
auxiliary residual, subject to the common small mass bound. -/
theorem actual_compressive_event_cubic {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) (i : Fin 3) :
    ∃ r C δ : ℝ, 0 < r ∧ 0 < C ∧ 0 < δ ∧ ∀ p ∈ K, ∀ a b : ℝ, 0 ≤ a → a ≤ r → 0 ≤ b → b ≤ r →
      ∀ (D : ℝ) (m : Bool) (A : WaveEvent.Result), ‖A.1‖ ≤ δ →
        WaveEvent.Solves γ D p (.ordinary i i (-a) (-b) m) A →
        ‖A.1-waveSlot i (-(a+b))‖+‖A.2‖ ≤ C*a*b*(a+b) := by
  obtain ⟨δ,hδ,hinj⟩ := fan_local_injective hg hK
  obtain ⟨r₁,C₁,hr₁,hC₁,hfan⟩ := cubic_compressive_fan hg hK i
  obtain ⟨r₂,C₂,hr₂,hC₂,hstate⟩ := compressive_composition hg hK i
  let C := C₁+C₂
  let r := min (min r₁ r₂) (min 1 (δ/(4*(C+1))))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨r,C,δ,by unfold r; positivity,hC,hδ,?_⟩
  intro p hp a b ha ha' hb hb' D m A hA hsolve
  have ha₁ := (le_min_iff.mp (le_min_iff.mp ha').1).1
  have hb₁ := (le_min_iff.mp (le_min_iff.mp hb').1).1
  have ha₂ := (le_min_iff.mp (le_min_iff.mp ha').1).2
  have hb₂ := (le_min_iff.mp (le_min_iff.mp hb').1).2
  have ha₃ := (le_min_iff.mp (le_min_iff.mp ha').2).1
  have hb₃ := (le_min_iff.mp (le_min_iff.mp hb').2).1
  have ha₄ := (le_min_iff.mp (le_min_iff.mp ha').2).2
  have hb₄ := (le_min_iff.mp (le_min_iff.mp hb').2).2
  let S := waveSlot i (-(a+b))
  have hS : S = waveSlot i (-a)+waveSlot i (-b) := by fin_cases i <;> simp [S,waveSlot] <;> ring
  have hEnd : fanEnd γ p S = spaceWave γ i (-(a+b)) p := by fin_cases i <;> simp [S,fanEnd,waveSlot,spaceWave_zero hg]
  cases m with
  | false =>
    obtain ⟨W,hW,hE⟩ := hfan p hp a b ha ha₁ hb hb₁
    have hB : C₁*a*b ≤ C := by
      have h := mul_le_of_le_one_right hC₁.le ha₃
      have h' := mul_le_of_le_one_right (show 0 ≤ C₁*a by positivity) hb₃
      unfold C; linarith
    have hS' : ‖S‖ = a+b := by
      change ‖waveSlot i (-(a+b))‖ = a+b
      rw [waveSlot_norm,abs_neg,abs_of_nonneg (add_nonneg ha hb)]
    have hW' : ‖W‖ ≤ δ := by
      have h := (norm_le_norm_sub_add W S).trans (add_le_add hE hS'.le)
      have h' := mul_le_mul_of_nonneg_right hB (show 0 ≤ a+b by positivity)
      have h₁ := (le_div_iff₀ (show 0 < 4*(C+1) by positivity)).mp ha₄
      have h₂ := (le_div_iff₀ (show 0 < 4*(C+1) by positivity)).mp hb₄
      nlinarith only [h,h',h₁,h₂,hδ]
    have hz : A.2 = 0 := hsolve.2.1
    have he := hsolve.1
    rw [hz,add_zero] at he
    have hEq : A.1 = W := hinj p hp A.1 W hA hW' (he.trans hW.symm)
    change ‖A.1-S‖+‖A.2‖ ≤ _
    rw [hEq,hz,norm_zero,add_zero]
    exact hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold C; linarith) ha) hb) (by positivity))
  | true =>
    have hEq : A.1 = S := hsolve.2.1.trans hS.symm
    have he := hsolve.1
    rw [hEq,hEnd] at he
    have haux : A.2 = spaceWave γ i (-b) (spaceWave γ i (-a) p)-spaceWave γ i (-(a+b)) p := by
      exact eq_sub_of_add_eq' he
    change ‖A.1-S‖+‖A.2‖ ≤ _
    rw [hEq,sub_self,norm_zero,zero_add,haux]
    exact (hstate p hp a b ha ha₂ hb hb₂).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold C; linarith) ha) hb) (by positivity))
end Glass.Interaction12
