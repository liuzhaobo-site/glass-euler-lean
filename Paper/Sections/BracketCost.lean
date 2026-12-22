import Paper.Sections.BracketBand
import Paper.Sections.Mixing

/-! §7.3. The three ordered mixing terms, including translation speed,
reconstruction scale and both spatial densities. -/
noncomputable section
open Set
namespace Glass

private theorem bracket_scale {h₀ h d q p b L U : ℝ}
    (hh₀ : 0 < h₀) (hh : h ∈ Icc (h₀/2) (2*h₀)) (hd : d ∈ Icc (1/2:ℝ) 3)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hL : 0 < L) (hb : b ∈ Icc L U) :
    h*d*q*p*b ∈ Icc (h₀/4*L*q*p) (6*h₀*U*q*p) := by
  have hh' : 0 ≤ h := (show 0 ≤ h₀/2 by positivity).trans hh.1
  have hd' : 0 ≤ d := (show (0:ℝ) ≤ 1/2 by norm_num).trans hd.1
  have hb' := hL.le.trans hb.1
  have hl : h₀/4 ≤ h*d := by
    calc
      _ = h₀/2*(1/2) := by ring
      _ ≤ _ := mul_le_mul hh.1 hd.1 (by norm_num) hh'
  have hu : h*d ≤ 6*h₀ := by
    calc
      _ ≤ 2*h₀*3 := mul_le_mul hh.2 hd.2 hd' (by positivity)
      _ = _ := by ring
  rw [show h*d*q*p*b = h*d*b*q*p by ring]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hl hb.1 hL.le (mul_nonneg hh' hd')) hq) hp,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hu hb.2 hb' (by positivity)) hq) hp⟩

theorem mixB_third {ι : Type*} {R : ι → GasMatrix} {i j : ι}
    (h : ℝ) (q v : ι → ℝ)
    (he : gasBracket (R i) (R j) = triLie 0 (bracketThird (R i) (R j)) 0) :
    mixB h q v R i j = triLie 0 (mixB h q v R i j 0 1) 0 := by
  unfold mixB
  rw [he,tri_scale,mul_zero]
  rfl

/-- The same constants work for every label set and for all three
interactions, even when one or both densities vanish. -/
theorem bracket_cost {γ h₀ : ℝ} (hg : 1 < γ) (hh₀ : 0 < h₀) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧
    ∀ x y h : ℝ, |x| ≤ δ → |y| ≤ δ → h ∈ Icc (h₀/2) (2*h₀) →
    ∀ {ι : Type*} (q v : ι → ℝ) (R : ι → GasMatrix) (i j : ι),
      v i - v j ∈ Icc (1/2:ℝ) 3 → 0 ≤ q i → 0 ≤ q j →
    let A := shockField γ (-1) x
    let D := shockField γ 1 y
    let K := gasGenerator γ 0 (-1) 0
    let z := mixB h q v R i j 0 1
    let B := Icc (c*q i*q j) (C*q i*q j)
    (R i = A → R j = D → -z ∈ B ∧ mixB h q v R i j = triLie 0 z 0) ∧
    (R i = A → R j = K → -z ∈ B ∧ mixB h q v R i j = triLie 0 z 0) ∧
    (R i = K → R j = D → z ∈ B ∧ mixB h q v R i j = triLie 0 z 0) := by
  obtain ⟨δ,hδ,hband⟩ := bracket_band hg
  let L := min (alpha γ) (beta γ/2)
  let U := max (3*alpha γ) (2*beta γ)
  have ha := (alpha_bounds hg).1
  have hb := beta_pos hg
  have hl : 0 < L := lt_min ha (by positivity)
  have hu : 0 < U := lt_max_of_lt_left (by positivity)
  refine ⟨δ,h₀/4*L,6*h₀*U,hδ,by positivity,by positivity,?_⟩
  intro x y h hx hy hh ι q v R i j hv hi hj
  obtain ⟨had,hak,hkd⟩ := hband x y hx hy
  obtain ⟨tad,tak,tkd⟩ := bracket_third_fields γ x y
  have ha' : Icc (alpha γ) (3*alpha γ) ⊆ Icc L U :=
    Icc_subset_Icc (min_le_left ..) (le_max_left ..)
  have hb' : Icc (beta γ/2) (2*beta γ) ⊆ Icc L U :=
    Icc_subset_Icc (min_le_right ..) (le_max_right ..)
  have hz : mixB h q v R i j 0 1 =
      h*(v i-v j)*q i*q j*bracketThird (R i) (R j) := rfl
  dsimp only
  refine ⟨fun hA hD => ⟨?_,mixB_third h q v ?_⟩,fun hA hK => ⟨?_,mixB_third h q v ?_⟩,
    fun hK hD => ⟨?_,mixB_third h q v ?_⟩⟩
  · rw [hz,hA,hD,←mul_neg]
    exact bracket_scale hh₀ hh hv hi hj hl (ha' had)
  · rw [hA,hD]
    exact tad
  · rw [hz,hA,hK,←mul_neg]
    exact bracket_scale hh₀ hh hv hi hj hl (hb' hak)
  · rw [hA,hK]
    exact tak
  · rw [hz,hK,hD]
    exact bracket_scale hh₀ hh hv hi hj hl (hb' hkd)
  · rw [hK,hD]
    exact tkd

end Glass
