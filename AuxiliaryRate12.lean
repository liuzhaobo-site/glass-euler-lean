import WeightPiece12
import LinkRate12
/-! Auxiliary discontinuities do not change any of the label weights
at fixed sign. Their total charge is proportional to the true
auxiliary mass, independently of the transversal/contact distinction. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
open New12 Initial12 Evolution12

theorem auxiliary_slope {H κ s u v c₀ c₁ A σ : ℝ} {P Q : ℝ → ℝ}
    (h : ReservePair H σ (fun _ => 0) P Q)
    (hk : 0 ≤ κ) (hH : κ*H ≤ 1) (hA : 1 ≤ A) (hσ : 0 ≤ σ)
    (hs : |c₀-s| ≤ A) (hs' : |c₁-s| ≤ A)
    (hd : |c₁-c₀| ≤ A*σ) (hu : |u| ≤ 1) (hv : |v-u| ≤ A*σ) :
    priced κ Q s c₁ v-priced κ P s c₀ u ≤ 5*A^2*σ := by
  have h₀ := zero_le_one.trans hA
  refine (h.transverse (v := v) (u := u) (g := 0) hk hσ h₀ (by positivity)
    hs hd hs' (by simp)).trans ?_
  rw [abs_sub_comm u]
  have h₁ := mul_le_mul_of_nonneg_right hH (show 0 ≤ |v-u| *A by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hH (show 0 ≤ |u| *(A*σ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hv h₀
  have h₄ := mul_le_mul_of_nonneg_right hu (mul_nonneg h₀ hσ)
  have h₅ := mul_le_mul_of_nonneg_right hA (mul_nonneg h₀ hσ)
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem auxiliary_rate {x y : Link} {d : Bool}
    {H κ s A σ : ℝ} {P Q : Fin 3 → ℝ → ℝ}
    (hp : ∀ j, ReservePair H σ (fun v => sideDelta d j v 3) (P j) (Q j))
    (hk : 0 ≤ κ) (hH : κ*H ≤ 1) (hA : 1 ≤ A) (hσ : 0 ≤ σ)
    (hs : ∀ i, |x.c i-s| ≤ A ∧ |y.c i-s| ≤ A)
    (hd : ∀ i, |y.c i-x.c i| ≤ A*σ) (hu : ∀ i, |x.q i| ≤ 1)
    (hv : ∀ i, |y.q i-x.q i| ≤ A*σ) :
    (∑ i, priced κ (Q i) s (y.c i) (y.q i)) -
    (∑ i, priced κ (P i) s (x.c i) (x.q i)) ≤ 15*A^2*σ := by
  rw [← Finset.sum_sub_distrib]
  have h (i : Fin 3) : ReservePair H σ (fun _ => 0) (P i) (Q i) := by
    simpa [sideDelta,rule,chooseSide] using hp i
  refine (Finset.sum_le_sum (fun i _ => auxiliary_slope
    (h i) hk hH hA hσ (hs i).1 (hs i).2 (hd i) (hu i) (hv i))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)


theorem sideDelta_abs (d : Bool) (i : Fin 3) (v : ℝ) (j : Fin 4) :
    |sideDelta d i v j| ≤ 1 := by
  unfold sideDelta
  have hf := (rule d i v).bounds j none false
  have ht := (rule d i v).bounds j none true
  exact abs_le.mpr ⟨by linarith [hf.2,ht.1],by linarith [hf.1,ht.2]⟩

theorem rough_slope {H κ s u v c₀ c₁ A σ : ℝ} {D P Q : ℝ → ℝ}
    (h : ReservePair H σ D P Q) (hD : |D v| ≤ 1)
    (hk : 0 ≤ κ) (hH : κ*H ≤ 1) (hA : 1 ≤ A) (hσ : 0 ≤ σ)
    (hs : |c₀-s| ≤ A) (hs' : |c₁-s| ≤ A)
    (hd : |c₁-c₀| ≤ A*σ) (hu : |u| ≤ 1) (hv : |v-u| ≤ A*σ) :
    priced κ Q s c₁ v-priced κ P s c₀ u ≤ (5*A^2+κ*A)*σ := by
  have h₀ := zero_le_one.trans hA
  have hs₀ : D v*(c₀-s) ≤ -(-A) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,neg_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hD).trans hs
  refine (h.transverse hk hσ h₀ (by positivity) hs hd hs' hs₀ (u := u)).trans ?_
  rw [abs_sub_comm u]
  have h₁ := mul_le_mul_of_nonneg_right hH (show 0 ≤ |v-u| *A by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hH (show 0 ≤ |u| *(A*σ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hv h₀
  have h₄ := mul_le_mul_of_nonneg_right hu (mul_nonneg h₀ hσ)
  have h₅ := mul_le_mul_of_nonneg_right hA (mul_nonneg h₀ hσ)
  have h₆ := mul_le_mul_of_nonneg_right hu (show 0 ≤ κ*A*σ by positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem rough_rate {x y : Link} {d : Bool} {j : Fin 4}
    {H κ s A σ : ℝ} {P Q : Fin 3 → ℝ → ℝ}
    (hp : ∀ i, ReservePair H σ (fun v => sideDelta d i v j) (P i) (Q i))
    (hk : 0 ≤ κ) (hH : κ*H ≤ 1) (hA : 1 ≤ A) (hσ : 0 ≤ σ)
    (hs : ∀ i, |x.c i-s| ≤ A ∧ |y.c i-s| ≤ A)
    (hd : ∀ i, |y.c i-x.c i| ≤ A*σ) (hu : ∀ i, |x.q i| ≤ 1)
    (hv : ∀ i, |y.q i-x.q i| ≤ A*σ) :
    (∑ i, priced κ (Q i) s (y.c i) (y.q i)) -
    (∑ i, priced κ (P i) s (x.c i) (x.q i)) ≤ 3*(5*A^2+κ*A)*σ := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun i _ => rough_slope
    (hp i) (sideDelta_abs d i (y.q i) j) hk hH hA hσ (hs i).1 (hs i).2
    (hd i) (hu i) (hv i))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Glass.MixedGrid12

