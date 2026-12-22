import Paper.Sections.Reset

/-! Uniform control of the intermediate state in the two-wave reset. -/

open Real
namespace Glass

variable {γ : ℝ}

/-- The supporting line to the exponential gives a global one-sided
bound for a gap difference, with the slope at either chosen endpoint. -/
private theorem gap_tangent (hg : 1 < γ) (x y S : ℝ) :
    alpha γ * zGap γ x S * (y-x) ≤ zGap γ y S - zGap γ x S := by
  have he : exp (alpha γ * (y-x)) * zGap γ x S = zGap γ y S := by
    unfold zGap gasH
    rw [← mul_div_assoc, ← exp_add]
    congr 2
    ring
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (alpha γ * (y-x)))
    (zGap_pos hg x S).le
  rw [he] at h
  linarith only [h]

private theorem gap_bounds (hg : 1 < γ) {x S M : ℝ} (hx : |x| ≤ M) (hs : |S| ≤ M) :
    zGap γ (-M) (-M) ≤ zGap γ x S ∧ zGap γ x S ≤ zGap γ M M := by
  have ha := (alpha_bounds hg).1
  have hγ : 0 < γ := zero_lt_one.trans hg
  have hb : 0 < beta γ := by unfold beta; positivity
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hs
  unfold zGap gasH
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
    apply exp_le_exp.mpr
  · exact add_le_add (mul_le_mul_of_nonneg_left hx₀ ha.le) (mul_le_mul_of_nonneg_left hs₀ hb.le)
  · exact add_le_add (mul_le_mul_of_nonneg_left hx₁ ha.le) (mul_le_mul_of_nonneg_left hs₁ hb.le)

private theorem gap_upper (hg : 1 < γ) {x y S U : ℝ}
    (hx : zGap γ x S ≤ U) (hy : zGap γ y S ≤ U) :
    |zGap γ y S - zGap γ x S| ≤ alpha γ * U * |y-x| := by
  have ha := (alpha_bounds hg).1
  have h (a b : ℝ) (hb : zGap γ b S ≤ U) :
      zGap γ b S - zGap γ a S ≤ alpha γ * U * |b-a| := by
    have ht : zGap γ b S - zGap γ a S ≤ alpha γ * zGap γ b S * (b-a) := by
      linarith only [gap_tangent hg b a S]
    exact ht.trans ((mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_pos ha (zGap_pos hg b S)).le).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb ha.le) (abs_nonneg _)))
  refine abs_le.mpr ⟨?_,h x y hy⟩
  have hr := h y x hx
  rw [abs_sub_comm x y] at hr
  linarith only [hr]

private theorem gap_lower (hg : 1 < γ) {x y S m : ℝ}
    (hx : m ≤ zGap γ x S) (hy : m ≤ zGap γ y S) :
    alpha γ * m * |y-x| ≤ |zGap γ y S - zGap γ x S| := by
  have h (a b : ℝ) (ha : m ≤ zGap γ a S) (hab : a ≤ b) :
      alpha γ * m * |b-a| ≤ |zGap γ b S - zGap γ a S| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (alpha_bounds hg).1.le) (sub_nonneg.mpr hab)).trans
      ((gap_tangent hg a b S).trans (le_abs_self _))
  rcases le_total x y with hxy | hxy
  · exact h x y hx hxy
  · rw [abs_sub_comm y x, abs_sub_comm (zGap γ y S)]
    exact h y x hy hxy

/-- No a priori bound on the log pressure q at the intermediate state is
needed. Small data keep its gap at least half the minimum endpoint gap. -/
theorem gap_uniform (hg : 1 < γ) {M : ℝ} (hm : 1 ≤ M) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ q₀ q₁ q S δ : ℝ,
      |q₀| ≤ M → |q₁| ≤ M → |S| ≤ M → 0 < δ → δ ≤ r → |q₁-q₀| ≤ 2*M*δ →
      |zGap γ q S - zGap γ q₀ S| + |zGap γ q₁ S - zGap γ q S| ≤
        |zGap γ q₁ S - zGap γ q₀ S| + 2*δ →
      |q-q₀| ≤ C*δ ∧ |q₁-q| ≤ C*δ ∧ |zGap γ q S - zGap γ q₀ S| ≤ C*δ := by
  let m := zGap γ (-M) (-M)
  let U := zGap γ M M
  let K := alpha γ * U * (2*M) + 2
  let D := alpha γ * (m/2)
  have hM : 0 < M := zero_lt_one.trans_le hm
  have ha := (alpha_bounds hg).1
  have hU : 0 < U := zGap_pos hg _ _
  have hm' : 0 < m := zGap_pos hg _ _
  have hK : 0 < K := by unfold K; positivity
  have hD : 0 < D := by unfold D; positivity
  let C := max 1 (max K (K/D))
  refine ⟨m/2/K,C,by positivity,le_max_left _ _,?_⟩
  intro q₀ q₁ q S δ h₀ h₁ hS hδ hδ' hclose hsum
  obtain ⟨hl₀,hu₀⟩ := gap_bounds hg h₀ hS
  obtain ⟨hl₁,hu₁⟩ := gap_bounds hg h₁ hS
  have htop := (gap_upper hg hu₀ hu₁).trans
    (mul_le_mul_of_nonneg_left hclose (mul_pos ha hU).le)
  have htot : |zGap γ q S - zGap γ q₀ S| + |zGap γ q₁ S - zGap γ q S| ≤ K*δ :=
    hsum.trans ((add_le_add htop le_rfl).trans_eq (by unfold K U; ring))
  have he₀ : |zGap γ q S - zGap γ q₀ S| ≤ K*δ :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans htot
  have he₁ : |zGap γ q₁ S - zGap γ q S| ≤ K*δ :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans htot
  have hsmall : K*δ ≤ m/2 := (le_div_iff₀' hK).mp hδ'
  have hh : m/2 ≤ zGap γ q S := by
    have h : m ≤ zGap γ q₀ S := hl₀
    linarith only [h,(abs_le.mp he₀).1,hsmall]
  have hC : K/D ≤ C := (le_max_right K _).trans (le_max_right _ _)
  have hbound (x : ℝ) (hx : D*x ≤ K*δ) : x ≤ C*δ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hC hδ.le)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hD).mpr hx
  exact ⟨hbound _ ((gap_lower hg ((half_lt_self hm').le.trans hl₀) hh).trans he₀),
    hbound _ ((gap_lower hg hh ((half_lt_self hm').le.trans hl₁)).trans he₁),
    he₀.trans (mul_le_mul_of_nonneg_right
      ((le_max_left K (K/D)).trans (le_max_right _ _)) hδ.le)⟩

end Glass
