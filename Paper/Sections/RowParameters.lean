import Paper.Sections.Motion

/-! §7.4. Uniform pointwise conclusions of (7.6), using the same constants
for every allocation point and every finite label set. The a,d entropy split
also holds for omitted entries, for which both coefficients vanish. -/
noncomputable section
namespace Glass

theorem SolvedEntry.upper_coefficients {h B σ q p D f y : ℝ} {L O I S T : GasMatrix}
    (he : SolvedEntry h B σ q p D f y L O I S T) (hh : 0 < h) (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hp : 0 ≤ p) :
    σ*f ≤ 2*B/h*(q*p) ∧ |y| ≤ 18*h*|f| := by
  rcases he with ⟨rfl,rfl,_⟩ | ⟨_,_,hs,hf⟩
  · rw [mul_zero,abs_zero,mul_zero]
    exact ⟨by positivity,le_rfl⟩
  obtain ⟨F,Y,_,hu,_,hr,hy,_⟩ := hs
  obtain ⟨rfl,rfl⟩ := hu f y hf
  exact ⟨hr,hy⟩

def RowParameters (γ h δ A B : ℝ) : Prop :=
  ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] (P : CrossingBook ι κ ν)
      {w V : ℝ} {Z : ℝ → GasMatrix} {q v Rv : Labels ι κ ν → ℝ}
      {R M : Labels ι κ ν → GasMatrix} {U : ι → ν → GasMatrix}
      {Tad : ι → κ → GasMatrix} {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
      {adOn : ι → κ → Prop} {akOn : ι → ν → Prop} {kdOn : ν → κ → Prop}
      (mI : ι → ℝ) (md : κ → ℝ),
    P.Geometry γ h δ w V Z q Rv R M →
    P.Equations γ w q v R M U Tad Tak Tkd adOn akOn kdOn →
    P.Columns γ V Z M →
    (∀ l, MassColumn γ V Z 1 0 (-1) 0 (4*shockCoeff γ*(mI l)^2) (M (la l))) →
    (∀ i, MassColumn γ V Z (-1) 0 (-1)
      (-deriv (jump γ) (md i)) (-deriv (jump γ) (md i)) (M (ld i))) →
    P.Rules h B (q ∘ la) (q ∘ ld) (q ∘ lk) M Tad Tak Tkd ∧
    (∀ l i, adOn l i →
      A/(12*h)*(q (la l)*q (ld i)) ≤ P.ad l i ∧
      P.ad l i ≤ 2*B/h*(q (la l)*q (ld i)) ∧ |P.yad l i| ≤ 18*h*|P.ad l i|) ∧
    (∀ l r, akOn l r →
      A/(12*h)*(q (la l)*q (lk r)) ≤ P.ak l r ∧
      P.ak l r ≤ 2*B/h*(q (la l)*q (lk r)) ∧ |P.yak l r| ≤ 18*h*|P.ak l r|) ∧
    (∀ r i, kdOn r i →
      A/(12*h)*(q (lk r)*q (ld i)) ≤ -P.kd r i ∧
      -P.kd r i ≤ 2*B/h*(q (lk r)*q (ld i)) ∧ |P.ykd r i| ≤ 18*h*|P.kd r i|) ∧
    ∀ l i, P.yad l i =
      (M (la l) 2 2 + P.D l i * deriv (jump γ) (md i)) * P.ad l i ∧
      0 ≤ M (la l) 2 2 * P.ad l i ∧
      M (la l) 2 2 * P.ad l i ≤ 4*shockCoeff γ*(mI l)^2*P.ad l i

theorem row_parameters {γ h : ℝ} (hg : 1 < γ) (hh : 0 < h) :
    ∃ δ A B : ℝ, 0 < δ ∧ 0 < A ∧ 0 < B ∧ RowParameters γ h δ A B := by
  obtain ⟨δ,A,B,hδ,hA,hB,solve⟩ := book_realize hg hh
  refine ⟨δ,A,B,hδ,hA,hB,?_⟩
  intro ι κ ν _ _ _ P w V Z q v Rv R M U Tad Tak Tkd adOn akOn kdOn mI md G E C hl hi
  obtain ⟨hr,had,hak,hkd⟩ := solve P G E
  refine ⟨hr,?_,?_,?_,?_⟩
  · intro l i hon
    refine ⟨had l i hon,?_⟩
    simpa only [one_mul,Function.comp_apply] using
      (hr.ad l i).upper_coefficients hh hB.le (G.density _) (G.density _)
  · intro l r hon
    refine ⟨hak l r hon,?_⟩
    simpa only [one_mul,Function.comp_apply] using
      (hr.ak l r).upper_coefficients hh hB.le (G.density _) (G.density _)
  · intro r i hon
    refine ⟨hkd r i hon,?_⟩
    simpa only [neg_one_mul,Function.comp_apply] using
      (hr.kd r i).upper_coefficients hh hB.le (G.density _) (G.density _)
  · intro l i
    have he := (G.control (hi i)).2.2.1
    have hdi : M (ld i) 2 2 = -deriv (jump γ) (md i) := le_antisymm he.2 he.1
    have hf : 0 ≤ P.ad l i := by
      simpa only [one_mul] using
        (hr.ad l i).signed (Or.inl rfl) (G.density _) (G.density _)
    have hb := (G.control (hl l)).2.2.1
    refine ⟨?_,mul_nonneg hb.1 hf,mul_le_mul_of_nonneg_right hb.2 hf⟩
    rw [C.yad_eq hg G E,hdi,mul_neg,sub_neg_eq_add]

end Glass
