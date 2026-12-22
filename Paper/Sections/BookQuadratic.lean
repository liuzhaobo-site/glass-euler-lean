import Paper.Sections.BookGeometry

/-! Quadratic coefficient of the stationary gains in the a,d crossings.
The mass bounds follow from the constructors of the integrated columns.
The resulting estimate also includes omitted rows. -/
noncomputable section
namespace Glass
variable {γ V h₀ δ h B : ℝ} {Z : ℝ → GasMatrix}

/-- Endpoint estimates for all acoustic columns. A principal d input
contributes at most 8 shockCoeff V², and an a column at most 16. -/
theorem MassColumn.quadratic {a b t lo hi : ℝ} {L : GasMatrix}
    (hc : MassColumn γ V Z a b t lo hi L) (hg : 1 < γ) (hv : 0 ≤ V)
    (hsmall : 2*V ≤ 1/2) (hb : b = 0) :
    -(8*shockCoeff γ*V^2) ≤ lo ∧ hi ≤ 16*shockCoeff γ*V^2 := by
  have hc₀ := shockCoeff_pos hg
  have h₁ : -(8*shockCoeff γ*V^2) ≤ 0 := by exact neg_nonpos.mpr (by positivity)
  have h₂ : 0 ≤ 16*shockCoeff γ*V^2 := mul_nonneg (by positivity) (pow_nonneg hv 2)
  cases hc with
  | a p m φ l hp hm ht hi hn hu =>
    have hm' : 0 ≤ ∑ i, m i := Finset.sum_nonneg (fun i _ => hm i)
    refine ⟨h₁,?_⟩
    calc
      _ ≤ 4*shockCoeff γ*(2*V)^2 := by gcongr
      _ = _ := by ring
  | d m φ l hm ht hi hn hu =>
    have hml : m l ≤ 2*V := (Finset.single_le_sum (f := m) (fun i _ => hm i)
      (Finset.mem_univ l)).trans ht
    have hl := hm l
    refine ⟨neg_le_neg ?_,(neg_nonpos.mpr (jump_strictMono hg).monotone.deriv_nonneg).trans h₂⟩
    calc
      _ ≤ 2*shockCoeff γ*(m l)^2 := (jump_deriv_bounds hg hl (hml.trans hsmall)).2
      _ ≤ 2*shockCoeff γ*(2*V)^2 := by gcongr
      _ = _ := by ring
  | simple a b t φ he hi hn hu =>
    rw [hb]
    exact ⟨h₁,h₂⟩
  | avg => exact ⟨h₁,h₂⟩

namespace CrossingBook

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {P : CrossingBook ι κ ν} {M : Labels ι κ ν → GasMatrix}
    {q v Rv : Labels ι κ ν → ℝ} {R : Labels ι κ ν → GasMatrix}
    {U : ι → ν → GasMatrix} {Tad : ι → κ → GasMatrix}
    {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : ι → κ → Prop} {akOn : ι → ν → Prop} {kdOn : ν → κ → Prop}

/-- The second coordinate of (7.6) in the a,d row. The input column
has entropy entry minus the jump derivative. -/
theorem Columns.yad_eq (hc : P.Columns γ V Z M) (hg : 1 < γ)
    (G : P.Geometry γ h₀ δ h V Z q Rv R M)
    (E : P.Equations γ h q v R M U Tad Tak Tkd adOn akOn kdOn)
    (l : ι) (i : κ) :
    P.yad l i = (M (la l) 2 2 - P.D l i * M (ld i) 2 2) * P.ad l i := by
  by_cases hon : adOn l i
  · have ht := (hc.ad_columns hg G E l i).1
    have he := (congrArg (fun N : GasMatrix => N 2 2) ((E.ad l i).1 hon).2.2).trans ht
    have hs := (G.control (hc.stationary P.dest)).2.2.1
    have hk : M (lk P.dest) 2 2 = -1 := le_antisymm hs.2 hs.1
    simp only [rowColumn,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,hk,hc.out_entropy G.control,mul_zero,add_zero] at he
    linarith only [he]
  · obtain ⟨hf,hy,_⟩ := (E.ad l i).2 hon
    rw [hf,hy,mul_zero]

theorem Columns.yad_bound (hc : P.Columns γ V Z M) (hg : 1 < γ)
    (hh : 0 < h₀) (hB : 0 ≤ B) (hv : 0 ≤ V) (hsmall : 2*V ≤ 1/2)
    (G : P.Geometry γ h₀ δ h V Z q Rv R M)
    (E : P.Equations γ h q v R M U Tad Tak Tkd adOn akOn kdOn)
    (hr : P.Rules h₀ B (q ∘ la) (q ∘ ld) (q ∘ lk) M Tad Tak Tkd)
    (l : ι) (i : κ) :
    |P.yad l i| ≤ (32*shockCoeff γ*(2*B/h₀)*V^2) * (q (la l) * q (ld i)) := by
  have hqa := G.density (la l)
  have hqd := G.density (ld i)
  have had : 0 ≤ P.ad l i ∧ P.ad l i ≤ 2*B/h₀*q (la l)*q (ld i) := by
    rcases hr.ad l i with ⟨hf,_,_⟩|⟨_,ha,hs,he⟩
    · rw [hf]
      exact ⟨le_rfl,by positivity⟩
    obtain ⟨hn,hup,_⟩ := hs.coefficients he hh ha hqa hqd (Or.inl rfl)
    rw [one_mul] at hn
    exact ⟨hn,(le_abs_self _).trans hup⟩
  obtain ⟨_,hl⟩ := hc.left l
  obtain ⟨_,hi⟩ := hc.input hg i
  have hleft := (G.control hl).2.2.1.2.trans (hl.quadratic hg hv hsmall rfl).2
  have hin := (hi.quadratic hg hv hsmall rfl).1.trans (G.control hi).2.2.1.1
  have hcoeff : M (la l) 2 2 - P.D l i * M (ld i) 2 2 ≤ 32*shockCoeff γ*V^2 := by
    have hp := mul_nonneg (shockCoeff_pos hg).le (sq_nonneg V)
    rcases hc.flag l i with e|e <;> rw [e] <;> linarith only [hp,hleft,hin]
  rw [abs_of_nonneg (hc.yad_nonneg hg hh G E hr l i),hc.yad_eq hg G E]
  have hpos := shockCoeff_pos hg
  calc
    _ ≤ 32*shockCoeff γ*V^2 * P.ad l i := mul_le_mul_of_nonneg_right hcoeff had.1
    _ ≤ 32*shockCoeff γ*V^2 * (2*B/h₀*q (la l)*q (ld i)) :=
      mul_le_mul_of_nonneg_left had.2 (by positivity)
    _ = _ := by ring

end CrossingBook
end Glass
