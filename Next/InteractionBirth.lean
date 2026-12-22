import Next.StrengthMass
import Next.PhantomWave
import Next.TwoWave

open Set
namespace Glass

/-- One radius and error constant cover the exact solver, a sorted
prediction with the residual carried at high speed, and the crossing
of an existing high speed jump. -/
theorem interaction_birth {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ p ∈ K, ∀ i : Fin 3, ∀ x : ℝ, |x| ≤ r →
      (∀ j : Fin 3, ∀ y : ℝ, |y| ≤ r →
        let z := spaceWave γ j y (spaceWave γ i x p)
        let s := waveSlot i x + waveSlot j y
        (∃ a, fanEnd γ p a = z ∧ ‖a-s‖ ≤ C*|x| * |y| ∧
          strengthMass i j x y a ≤ C*|x| * |y| ∧
          |a.1| + |a.2.1| + |a.2.2| ≤ |x| + |y| + C*|x| * |y|) ∧
        (∃ e, fanEnd γ p s + e = z ∧ strengthMass i j x y s = 0 ∧ ‖e‖ ≤ C*|x| * |y|)) ∧
      (∀ e : ℝ × ℝ × ℝ, ‖e‖ ≤ r →
        ∃ e', spaceWave γ i x (p+e) = spaceWave γ i x p + e' ∧
          ‖e'-e‖ ≤ C * |x| * ‖e‖ ∧ ‖e'‖ ≤ (1 + C * |x|) * ‖e‖) := by
  obtain ⟨r,B,hr,hB,h⟩ := two_wave_resolution hg hK
  obtain ⟨s,D,hs,hD,hp⟩ := predict_fan hg hK
  obtain ⟨t,E,ht,hE,he⟩ := phantom_wave hg hK
  let C := 3*B+D+E
  have hC : 0 < C := by unfold C; positivity
  have mono {U : ℝ} (hu : U ≤ C) (x y : ℝ) :
      U * |x| * |y| ≤ C * |x| * |y| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (abs_nonneg x)) (abs_nonneg y)
  refine ⟨min r (min s t),C,lt_min hr (lt_min hs ht),hC,?_⟩
  intro p hk i x hx
  simp only [le_min_iff] at hx
  constructor
  · intro j y hy z w
    simp only [le_min_iff] at hy
    obtain ⟨a,ha,hb,_⟩ := h i j p hk x y hx.1 hy.1
    have hm := (strength_mass i j x y a).trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 3))
    rw [← mul_assoc,← mul_assoc] at hm
    have hm' := hm.trans (mono (by unfold C; linarith) x y)
    refine ⟨⟨a,ha,hb.trans (mono (by unfold C; linarith) x y),hm',
      (strengthMass_growth i j x y a).trans (add_le_add le_rfl hm')⟩,?_⟩
    exact ⟨z - fanEnd γ p w,by abel,strengthMass_predicted i j x y,
      (hp i j p hk x y hx.2.1 hy.2.1).trans (mono (by unfold C; linarith) x y)⟩
  · intro e hle
    simp only [le_min_iff] at hle
    obtain ⟨e',ha,hb,hc⟩ := (he i p hk x e hx.2.2 hle.2.2).2
    have hl := mul_le_mul_of_nonneg_right (show E ≤ C by unfold C; linarith) (abs_nonneg x)
    exact ⟨e',ha,hb.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg e)),
      hc.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hl) (norm_nonneg e))⟩

end Glass

