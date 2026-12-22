import TangentCross12
open Set Real Metric
open scoped NNReal
noncomputable section
namespace Glass.Interaction12

theorem shock_fan_zero {γ : ℝ} (hg : 1 < γ) (i : Fin 3) (p : ℝ × ℝ × ℝ) :
    rowShockSpeed γ i 0 p = fanSpeed γ i p := by
  fin_cases i <;> simp [rowShockSpeed,fanSpeed,spaceWave_zero hg,neg_mul]

theorem front_speed_consistent {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)}
    (hk : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {δ σ s : ℝ} {p : ℝ × ℝ × ℝ} {i : Fin 3},
      0 ≤ δ → FrontAccuracy γ δ K p i σ s → |s-rowShockSpeed γ i σ p| ≤ L*δ := by
  obtain ⟨J,hJ⟩ := row_speed_lip hg hk
  obtain ⟨W,hW,hmag⟩ := wave_magnitude hg hk
  let L := 1+(J:ℝ)*(W+1)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro δ σ s p i hd ha
  obtain ⟨hp,hp',hσ,hs⟩ := ha
  have hJ₀ : 0 ≤ (J:ℝ) := J.coe_nonneg
  by_cases h : σ ≤ 0 ∨ i = 1
  · have hs' : |s-rowShockSpeed γ i σ p| ≤ δ := by simpa [h] using hs
    have hL₁ : 1 ≤ L := by unfold L; exact le_add_of_nonneg_right (by positivity)
    exact hs'.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL₁ hd)
  obtain ⟨hδ,hpos,_⟩ := (show σ ≤ δ ∧ PositiveSpeed γ i σ p s ∧
      ∀ r ∈ Icc 0 σ, spaceWave γ i r p ∈ K by simpa [h] using hs)
  have hσ₀ : 0 < σ := lt_of_not_ge (fun e => h (Or.inl e))
  have hσ₁ : σ ≤ 1 := (le_abs_self σ).trans hσ
  have hz : (0,p) ∈ Icc (-1:ℝ) 1 ×ˢ K := ⟨by norm_num,hp⟩
  have hq : (0,spaceWave γ i σ p) ∈ Icc (-1:ℝ) 1 ×ˢ K := ⟨by norm_num,hp'⟩
  have hσp : (σ,p) ∈ Icc (-1:ℝ) 1 ×ˢ K := ⟨⟨by linarith only [hσ₀],hσ₁⟩,hp⟩
  have h1 := (hJ i).norm_sub_le hσp hz
  have h1' : |rowShockSpeed γ i σ p-fanSpeed γ i p| ≤ (J:ℝ)*σ := by
    simpa [shock_fan_zero hg,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hσ₀,hσ₀.le] using h1
  have h2 := (hJ i).norm_sub_le hq hz
  have h2' : |fanSpeed γ i (spaceWave γ i σ p)-fanSpeed γ i p| ≤ (J:ℝ)*(W*σ) := by
    have hnorm := hmag i p hp σ hσ
    rw [abs_of_pos hσ₀] at hnorm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hnorm hJ₀)
    simpa [shock_fan_zero hg,Prod.norm_def,Real.norm_eq_abs] using h2
  have h3 := hpos hσ₀
  have h4 : |s-fanSpeed γ i p| ≤ (J:ℝ)*(W*σ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr h3.1)]
    exact (sub_le_sub_right h3.2 _).trans ((le_abs_self _).trans h2')
  calc
    _ ≤ |s-fanSpeed γ i p|+|fanSpeed γ i p-rowShockSpeed γ i σ p| := abs_sub_le _ _ _
    _ ≤ (J:ℝ)*(W*σ)+(J:ℝ)*σ := add_le_add h4 (by rwa [abs_sub_comm])
    _ ≤ L*δ := by
      unfold L
      nlinarith only [mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ (J:ℝ)*(W+1)),hd]
end Glass.Interaction12


namespace Glass.Interaction12
open Set Metric Real
open scoped NNReal

theorem front_speed_stability {γ : ℝ} (hg : 1 < γ) {K : Set (ℝ × ℝ × ℝ)}
    (hk : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {δ ε σ τ s v : ℝ} {p q : ℝ × ℝ × ℝ} {i : Fin 3},
      0 ≤ δ → 0 ≤ ε → FrontAccuracy γ δ K p i σ s → FrontAccuracy γ ε K q i τ v →
      |s-v| ≤ L*(δ+ε+|σ-τ|+‖p-q‖) := by
  obtain ⟨A,hA,ha⟩ := front_speed_consistent hg hk
  obtain ⟨J,hJ⟩ := row_speed_lip hg hk
  let L := max A (J:ℝ)
  have hL : 0 < L := hA.trans_le (le_max_left _ _)
  have hJA : (J:ℝ) ≤ L := le_max_right _ _
  have hAA : A ≤ L := le_max_left _ _
  refine ⟨L,hL,?_⟩
  intro δ ε σ τ s v p q i hd he hp hq
  have hp' : (σ,p) ∈ Icc (-1:ℝ) 1 ×ˢ K := ⟨abs_le.mp hp.2.2.1,hp.1⟩
  have hq' : (τ,q) ∈ Icc (-1:ℝ) 1 ×ˢ K := ⟨abs_le.mp hq.2.2.1,hq.1⟩
  have h₁ := ha hd hp
  have h₂ := ha he hq
  have h₃ := (hJ i).norm_sub_le hp' hq'
  have h₃' : |rowShockSpeed γ i σ p-rowShockSpeed γ i τ q| ≤
      (J:ℝ)*(|σ-τ|+‖p-q‖) := by
    refine (show |rowShockSpeed γ i σ p-rowShockSpeed γ i τ q| ≤ (J:ℝ)*max |σ-τ| ‖p-q‖ by
      simpa [Prod.norm_def,Real.norm_eq_abs] using h₃).trans ?_
    apply mul_le_mul_of_nonneg_left _ J.coe_nonneg
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hx : |s-v| ≤ |s-rowShockSpeed γ i σ p|+
      |rowShockSpeed γ i σ p-rowShockSpeed γ i τ q|+|rowShockSpeed γ i τ q-v| := by
    exact (abs_sub_le s (rowShockSpeed γ i τ q) v).trans
      (add_le_add (abs_sub_le s (rowShockSpeed γ i σ p) (rowShockSpeed γ i τ q)) le_rfl)
  have hv := (mul_le_mul_of_nonneg_right hAA hd)
  have hw := (mul_le_mul_of_nonneg_right hAA he)
  have hy := mul_le_mul_of_nonneg_right hJA (add_nonneg (abs_nonneg (σ-τ)) (norm_nonneg (p-q)))
  rw [abs_sub_comm (rowShockSpeed γ i τ q) v] at hx
  linarith only [hx,h₁,h₂,h₃',hv,hw,hy]
end Glass.Interaction12
