import Paper.Sections.LieDefs

/-! Mixing of finitely many labels, §7.3. The family ranking 0, 1, 2
means a, k, d (descending family speed). All identities are pointwise. -/
noncomputable section
namespace Glass

def gasBracket (A B : GasMatrix) : GasMatrix := A * B - B * A

theorem triLie_bracket (r t s r' t' s' : ℝ) :
    gasBracket (triLie r t s) (triLie r' t' s') = triLie 0 (r*t' - r'*t) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gasBracket,triLie,mul_comm]

theorem mixing_basic (γ : ℝ) :
    let a := gasGenerator γ 1 0 (-1)
    let k := gasGenerator γ 0 (-1) 0
    let d := gasGenerator γ (-1) 0 (-1)
    gasBracket a d = gasGenerator γ 0 0 (-2 * alpha γ) ∧
    gasBracket a k = gasGenerator γ 0 0 (-beta γ) ∧
    gasBracket k d = gasGenerator γ 0 0 (beta γ) := by
  dsimp only [gasGenerator]
  simp only [triLie_bracket,mul_zero,mul_one,mul_neg,add_zero,zero_add]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> ring

theorem triGroup_bracket {h v s : ℝ} (hz : IsUnit (triGroup h v s))
    (r t u r' t' u' : ℝ) :
    triGroup h v s * gasBracket (triLie r t u) (triLie r' t' u') * (triGroup h v s)⁻¹ =
      h • gasBracket (triLie r t u) (triLie r' t' u') := by
  have he (w : ℝ) : triGroup h v s * triLie 0 w 0 = (h • triLie 0 w 0) * triGroup h v s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [triGroup,triLie,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [triLie_bracket,he]
  exact Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hz)

variable {ι : Type*} [Fintype ι]

def mixR (q : ι → ℝ) (R : ι → GasMatrix) : GasMatrix :=
  ∑ l, q l • R l

def mixPhi (q c : ι → ℝ) (R : ι → GasMatrix) : GasMatrix :=
  ∑ i, (c i * q i) • R i

def mixB (h : ℝ) (q c : ι → ℝ) (R : ι → GasMatrix) (l i : ι) : GasMatrix :=
  (h * (c l - c i) * q l * q i) • gasBracket (R l) (R i)

private theorem mix_expand (Z : GasMatrix) (q c : ι → ℝ) (R : ι → GasMatrix) :
    Z * gasBracket (mixR q R) (mixPhi q c R) * Z⁻¹ =
      ∑ l, ∑ i, Z * gasBracket (q l • R l) ((c i * q i) • R i) * Z⁻¹ := by
  have h (A B : ι → GasMatrix) :
      gasBracket (∑ l, A l) (∑ i, B i) = ∑ l, ∑ i, gasBracket (A l) (B i) := by
    unfold gasBracket
    simp_rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i l => B i * A l)]
  rw [mixR,mixPhi,h]
  simp_rw [Finset.mul_sum,Finset.sum_mul]

private theorem mix_one {h v s : ℝ} (hz : IsUnit (triGroup h v s))
    {A B : GasMatrix} (ha : ∃ r t u, A = triLie r t u) (hb : ∃ r t u, B = triLie r t u)
    (x y : ℝ) :
    triGroup h v s * gasBracket (x • A) (y • B) * (triGroup h v s)⁻¹ =
      (x*y*h) • gasBracket A B := by
  have he : gasBracket (x • A) (y • B) = (x*y) • gasBracket A B := by
    rw [gasBracket,gasBracket,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      smul_smul,smul_smul,mul_comm y x,smul_sub]
  rw [he,mul_smul_comm,smul_mul_assoc]
  obtain ⟨r,t,u,rfl⟩ := ha
  obtain ⟨r',t',u',rfl⟩ := hb
  rw [triGroup_bracket hz,smul_smul]

private theorem sum_skew (D : ι → ι → GasMatrix) (hd : ∀ i j, D i j = -D j i) :
    ∑ i, ∑ j, D i j = 0 := by
  have h : ∑ i, ∑ j, D i j = -(∑ i, ∑ j, D i j) := by
    calc
      _ = ∑ i, ∑ j, -D j i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hd i j
      _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.sum_neg_distrib]
  ext i j
  have h' := congrArg (fun M : GasMatrix => M i j) h
  simp only [Matrix.neg_apply] at h'
  rw [Matrix.zero_apply]
  linarith only [h']

/-- All equal-family terms vanish after pairing the two orders. Unequal
families contribute exactly one pair, oriented by the family ranking. -/
theorem mixing {h v s : ℝ} (hz : IsUnit (triGroup h v s)) (family : ι → Fin 3)
    (q c : ι → ℝ) (R : ι → GasMatrix) (hR : ∀ i, ∃ r t u, R i = triLie r t u)
    (hsame : ∀ l i, family l = family i → q l * q i = 0 ∨ c l = c i ∨ R l = R i) :
    triGroup h v s * gasBracket (mixR q R) (mixPhi q c R) * (triGroup h v s)⁻¹ =
      -(∑ l, ∑ i, if family l < family i then mixB h q c R l i else 0) := by
  let P := fun l i => if family l < family i then mixB h q c R l i else 0
  let D := fun l i => (q l * (c i * q i) * h) • gasBracket (R l) (R i) + P l i
  have hc (l i : ι) : gasBracket (R i) (R l) = -gasBracket (R l) (R i) :=
    (neg_sub _ _).symm
  have hs (l i : ι) (hlt : family l < family i) : D l i = -D i l := by
    unfold D P
    rw [ite_eq_left hlt,ite_eq_right hlt.not_gt,add_zero,mixB,hc l i,smul_neg,neg_neg,← add_smul]
    congr 1
    ring
  have hd (l i : ι) : D l i = -D i l := by
    rcases lt_trichotomy (family l) (family i) with hlt | heq | hgt
    · exact hs l i hlt
    · unfold D P
      rw [ite_eq_right heq.not_lt,ite_eq_right heq.symm.not_lt,add_zero,add_zero,hc l i,smul_neg,neg_neg]
      rcases hsame l i heq with hq | he | he
      · rcases mul_eq_zero.mp hq with hq | hq <;> simp [hq]
      · rw [he]
        congr 1
        ring
      · rw [he]
        simp [gasBracket]
    · rw [hs i l hgt,neg_neg]
  have hsum := sum_skew D hd
  unfold D at hsum
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [mix_expand]
  simp_rw [show ∀ l i, triGroup h v s * gasBracket (q l • R l) ((c i*q i) • R i) *
    (triGroup h v s)⁻¹ = (q l * (c i*q i) * h) • gasBracket (R l) (R i) from
      fun l i => mix_one hz (hR l) (hR i) _ _]
  exact eq_neg_of_add_eq_zero_left hsum

end Glass
