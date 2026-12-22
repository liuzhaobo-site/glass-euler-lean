import Next.FanInverse
import Next.PredictFan
import Next.SmallWaves

open Set
namespace Glass

/-- Exact three-family resolution of two incoming waves. All signs, all
family orders, and all base points in the compact set share the constants. -/
theorem two_wave_resolution {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ i j : Fin 3, ∀ p ∈ K, ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
        ∃ a : ℝ × ℝ × ℝ,
          fanEnd γ p a = spaceWave γ j y (spaceWave γ i x p) ∧
          ‖a - (waveSlot i x + waveSlot j y)‖ ≤ C * |x| * |y| ∧
          ‖a‖ ≤ |x| + |y| + C * |x| * |y| := by
  obtain ⟨δ,L,hδ,hL,hi⟩ := fan_inverse hg hK
  obtain ⟨b,hb,hs⟩ := small_waves hg hK hδ
  obtain ⟨r,C,hr,hC,hp⟩ := predict_fan hg hK
  refine ⟨min (δ/2) (min b r),L*C,by positivity,by positivity,?_⟩
  intro i j p hpk x y hx hy
  simp only [le_min_iff] at hx hy
  have hm := (norm_add_le (waveSlot i x) (waveSlot j y))
  rw [waveSlot_norm,waveSlot_norm] at hm
  obtain ⟨a,ha,he⟩ := hi p hpk _ _ (hm.trans (by linarith only [hx.1,hy.1]))
    (hs i j p hpk x y hx.2.1 hy.2.1)
  have hz := he.trans (mul_le_mul_of_nonneg_left (hp i j p hpk x y hx.2.2 hy.2.2) hL.le)
  rw [← mul_assoc,← mul_assoc] at hz
  refine ⟨a,ha,hz,?_⟩
  exact (norm_le_norm_sub_add a (waveSlot i x + waveSlot j y)).trans
    ((add_le_add hz hm).trans_eq (add_comm _ _))

end Glass

