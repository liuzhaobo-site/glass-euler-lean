import WeightFlow12

/-! Scalar estimates recovering the signed acoustic residual from the
momentum identity and the transverse estimates. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12

structure Link where
  q : Fin 3 → ℝ
  c : Fin 3 → ℝ
  w : Fin 3 → ℝ

namespace Link

def amount (x : Link) (s : ℝ) (i : Fin 3) := x.w i * ((x.c i-s)*x.q i)
def rest (x : Link) (i : Fin 3) :=
  ∑ j ∈ (Finset.univ.erase i), |x.q j|
def load (x y : Link) (i : Fin 3) (δ : ℝ) :=
  δ+x.rest i+ |x.q i| * |y.q i|

theorem rest_nonneg (x : Link) (i : Fin 3) : 0 ≤ x.rest i := by
  unfold rest
  positivity

theorem rest_le (x : Link) {i j : Fin 3} (h : j ≠ i) : |x.q j| ≤ x.rest i :=
  Finset.single_le_sum (f := fun j => |x.q j|) (fun _ _ => abs_nonneg _) (Finset.mem_erase.mpr
    ⟨h,Finset.mem_univ _⟩)

theorem load_nonneg (x y : Link) (i : Fin 3) {δ : ℝ} (hd : 0 ≤ δ) :
    0 ≤ x.load y i δ := by unfold load; have := x.rest_nonneg i; positivity

variable {x y : Link} {i j : Fin 3} {s A δ σ : ℝ}

structure Motion (x y : Link) (i : Fin 3) (s A σ δ : ℝ) : Prop where
  scale : 1 ≤ A
  wave : 0 ≤ σ
  mesh : 0 ≤ δ
  coeff : ∀ j, |y.w j| ≤ A
  away : i ≠ 1 → 1 ≤ A * |y.w i|
  speed : ∀ j, |x.c j-s| ≤ A ∧ |y.c j-s| ≤ A
  coeff_change : ∀ j, |y.w j-x.w j| ≤ A*σ
  speed_change : ∀ j, |y.c j-x.c j| ≤ A*σ
  strength_change : ∀ j, j ≠ i → |y.q j-x.q j| ≤ A*σ*x.load y i δ
  tilt : |∑ j, (y.amount s j-x.amount s j)| ≤ A*σ*δ

theorem Motion.off (h : Motion x y i s A σ δ) (hj : j ≠ i) :
    |y.amount s j-x.amount s j| ≤ 3*A^3*σ*x.load y i δ := by
  have hA := zero_le_one.trans h.scale
  have hσ := h.wave
  have hδ := h.mesh
  have hq : |x.q j| ≤ x.load y i δ :=
    (x.rest_le hj).trans (by unfold load; linarith [mul_nonneg (abs_nonneg (x.q i)) (abs_nonneg (y.q i))])
  have eq : y.amount s j-x.amount s j =
      y.w j*(y.c j-s)*(y.q j-x.q j) +
      y.w j*(y.c j-x.c j)*x.q j + (y.w j-x.w j)*(x.c j-s)*x.q j := by
    unfold amount
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  have h₁ := mul_le_mul (mul_le_mul (h.coeff j) (h.speed j).2 (abs_nonneg _) hA)
    (h.strength_change j hj) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul (h.coeff j) (h.speed_change j) (abs_nonneg _) hA)
    hq (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul (mul_le_mul (h.coeff_change j) (h.speed j).1 (abs_nonneg _) (by positivity))
    hq (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h.scale
    (mul_nonneg (mul_nonneg (sq_nonneg A) hσ) (x.load_nonneg y i hδ))
  linarith only [h₁,h₂,h₃,h₄]

theorem Motion.center (h : Motion x y i s A σ δ) :
    |y.amount s i-x.amount s i| ≤ 7*A^3*σ*x.load y i δ := by
  have hδ := h.mesh
  have hσ := h.wave
  have hA := zero_le_one.trans h.scale
  have ha : A ≤ A^3 := by simpa using (pow_le_pow_right₀ h.scale (by decide : 1 ≤ 3))
  have hd : δ ≤ x.load y i δ := by
    unfold load
    linarith [x.rest_nonneg i,mul_nonneg (abs_nonneg (x.q i)) (abs_nonneg (y.q i))]
  have h₀ := h.tilt.trans (mul_le_mul (mul_le_mul_of_nonneg_right ha hσ) hd
    hδ (by positivity))
  have h₁ : |∑ j ∈ Finset.univ.erase i, (y.amount s j-x.amount s j)| ≤
      6*A^3*σ*x.load y i δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j hj => h.off (Finset.mem_erase.mp hj).1)).trans ?_
    rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    <;> ring_nf
    <;> exact le_rfl
  let f := fun j => y.amount s j-x.amount s j
  have he : y.amount s i-x.amount s i = (∑ j, f j) - ∑ j ∈ Finset.univ.erase i, f j :=
    (eq_sub_iff_add_eq.mpr (Finset.add_sum_erase _ f (Finset.mem_univ i)))
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add h₀ h₁).trans (le_of_eq (by ring)))

theorem Motion.signed (h : Motion x y i s A σ δ) (hi : i ≠ 1)
    (hu : |x.q i| ≤ 1) (hc : |x.c i-s| ≤ A*(|y.q i| +(δ+x.rest i))) :
    |(y.c i-s)*y.q i-(x.c i-s)*x.q i| ≤ 8*A^4*σ*x.load y i δ := by
  have hδ := h.mesh
  have hσ := h.wave
  have hA := zero_le_one.trans h.scale
  have hE := x.rest_nonneg i
  have hL := x.load_nonneg y i hδ
  have h₀ : |x.c i-s| * |x.q i| ≤ A*x.load y i δ := by
    refine (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans ?_
    unfold load
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hA (add_nonneg hδ hE))]
  let z := (y.c i-s)*y.q i-(x.c i-s)*x.q i
  have he : y.w i*z = (y.amount s i-x.amount s i) - (y.w i-x.w i)*((x.c i-s)*x.q i) := by
    unfold z amount
    ring
  have hb : |y.w i*z| ≤ 8*A^3*σ*x.load y i δ := by
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hw := mul_le_mul (h.coeff_change i) h₀
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    have hh := mul_le_mul_of_nonneg_right h.scale (mul_nonneg (mul_nonneg (sq_nonneg A) hσ) hL)
    linarith only [h.center,hw,hh]
  rw [abs_mul] at hb
  have hd := mul_le_mul_of_nonneg_right (h.away hi) (abs_nonneg z)
  have ha := mul_le_mul_of_nonneg_left hb hA
  change |z| ≤ _
  linarith only [ha,hd]

end Link
end Glass.MixedGrid12

