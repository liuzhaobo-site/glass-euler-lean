import Next.SlabProfile

/-! Exact comparison on two unrelated front grids. The mixed finite
difference accounts for crossings using max of the two positions.
No common refinement, generic-position hypothesis, or numerical
quadrature is required. -/
noncomputable section
open Set MeasureTheory Real
namespace Glass.MixedGrid12
variable {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ} {v : ℕ → ℕ → ℝ}

def rank (x : Fin n → ℝ) (z : ℝ) :=
  (Finset.univ.filter fun i => x i ≤ z).card

def step (p z : ℝ) := if p ≤ z then (1:ℝ) else 0
def cut (p z : ℝ) := step p z - step 0 z

def dx (v : ℕ → ℕ → ℝ) (i j : ℕ) := v (i+1) j - v i j
def dy (v : ℕ → ℕ → ℝ) (i j : ℕ) := v i (j+1) - v i j
def mixed (v : ℕ → ℕ → ℝ) (i j : ℕ) := dx v i (j+1) - dx v i j

def form (v : ℕ → ℕ → ℝ) (p : Fin n → ℝ) (q : Fin m → ℝ)
    (r : Fin n → Fin m → ℝ) :=
  (∑ i, p i * dx v i.val 0) + (∑ j, q j * dy v 0 j.val) +
    ∑ i, ∑ j, r i j * mixed v i.val j.val

theorem form_sub (v : ℕ → ℕ → ℝ) (p p' : Fin n → ℝ) (q q' : Fin m → ℝ)
    (r r' : Fin n → Fin m → ℝ) :
    form v (p-p') (q-q') (r-r') = form v p q r - form v p' q' r' := by
  simp only [form,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

private theorem step_sum (hx : Monotone x) (u : ℕ → ℝ) (z : ℝ) :
    ∑ i, step (x i) z * (u (i.val+1)-u i.val) = u (rank x z)-u 0 := by
  simpa [leftTailSum,step,rank,ite_mul] using tail_reconstruction x u hx z

private theorem step_max (p q z : ℝ) : step (max p q) z = step p z * step q z := by
  by_cases h : p ≤ z <;> by_cases k : q ≤ z <;> simp [step,h,k]

theorem table_eval (hx : Monotone x) (hy : Monotone y) (v : ℕ → ℕ → ℝ) (z : ℝ) :
    form v (fun i => step (x i) z) (fun j => step (y j) z)
      (fun i j => step (max (x i) (y j)) z) = v (rank x z) (rank y z)-v 0 0 := by
  have h₁ (j : ℕ) : ∑ i, step (x i) z * dx v i.val j = v (rank x z) j-v 0 j :=
    step_sum hx (fun i => v i j) z
  have h₂ : ∑ j, step (y j) z * dy v 0 j.val = v 0 (rank y z)-v 0 0 :=
    step_sum hy (v 0) z
  have h₃ (i : Fin n) : (∑ j, step (max (x i) (y j)) z * mixed v i.val j.val) =
      step (x i) z * dx v i.val (rank y z) - step (x i) z * dx v i.val 0 := by
    have h : ∑ j, step (y j) z * mixed v i.val j.val =
        dx v i.val (rank y z)-dx v i.val 0 := step_sum hy (dx v i.val) z
    simp only [step_max,mul_assoc,← Finset.mul_sum,h,mul_sub]
  unfold form
  simp only [h₃,Finset.sum_sub_distrib,h₁,h₂]
  ring

theorem table_profile (hx : Monotone x) (hy : Monotone y)
    (h₀ : v 0 0 = 0) (h₁ : v n m = 0) (z : ℝ) :
    v (rank x z) (rank y z) =
    form v (fun i => cut (x i) z) (fun j => cut (y j) z)
      (fun i j => cut (max (x i) (y j)) z) := by
  have h := form_sub v (fun i => step (x i) z) (fun _ => step 0 z)
    (fun j => step (y j) z) (fun _ => step 0 z)
    (fun i j => step (max (x i) (y j)) z) (fun _ _ => step 0 z)
  have h' := table_eval (x := fun _ : Fin n => (0:ℝ)) (y := fun _ : Fin m => (0:ℝ))
    monotone_const monotone_const v z
  simp only [max_self] at h'
  rw [table_eval hx hy v z,h'] at h
  refine Eq.trans ?_ h.symm
  by_cases hz : 0 ≤ z <;> simp [rank,hz,h₀,h₁]

theorem cut_integral (p : ℝ) : Integrable (cut p) ∧ (∫ z, cut p z) = -p := by
  rcases le_total 0 p with hp|hp
  · have he : cut p = (Ico 0 p).indicator (fun _ => (-1:ℝ)) := by
      funext z
      rcases lt_or_ge z 0 with hz|hz
      · simp [cut,step,hz.not_ge,(hz.trans_le hp).not_ge,indicator,mem_Ico]
      by_cases hs : p ≤ z
      · simp [cut,step,hz,hs,indicator,mem_Ico,hs.not_gt]
      simp [cut,step,hz,hs,indicator,mem_Ico,lt_of_not_ge hs]
    rw [he]
    refine ⟨(integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp [Real.volume_Ico])),?_⟩
    rw [integral_indicator measurableSet_Ico,setIntegral_const,
      Real.volume_real_Ico_of_le hp,sub_zero,smul_eq_mul,mul_neg_one]
  have he : cut p = (Ico p 0).indicator (fun _ => (1:ℝ)) := by
    funext z
    rcases lt_or_ge z p with hz|hz
    · simp [cut,step,hz.not_ge,(hz.trans_le hp).not_ge,indicator,mem_Ico]
    by_cases hs : 0 ≤ z
    · simp [cut,step,hz,hs,indicator,mem_Ico,hs.not_gt]
    simp [cut,step,hz,hs,indicator,mem_Ico,lt_of_not_ge hs]
  rw [he]
  refine ⟨(integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (by simp [Real.volume_Ico])),?_⟩
  rw [integral_indicator measurableSet_Ico,setIntegral_const,
    Real.volume_real_Ico_of_le hp,zero_sub,smul_eq_mul,mul_one]

def value (v : ℕ → ℕ → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :=
  -form v x y (fun i j => max (x i) (y j))

theorem table_integral (hx : Monotone x) (hy : Monotone y)
    (h₀ : v 0 0 = 0) (h₁ : v n m = 0) :
    Integrable (fun z => v (rank x z) (rank y z)) ∧
    (∫ z, v (rank x z) (rank y z)) = value v x y := by
  let P (i : Fin n) (z : ℝ) := cut (x i) z * dx v i.val 0
  let Q (j : Fin m) (z : ℝ) := cut (y j) z * dy v 0 j.val
  let R (i : Fin n) (j : Fin m) (z : ℝ) := cut (max (x i) (y j)) z * mixed v i.val j.val
  have hp (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (P i) :=
    (cut_integral _).1.mul_const _
  have hq (j : Fin m) (_ : j ∈ Finset.univ) : Integrable (Q j) :=
    (cut_integral _).1.mul_const _
  have hr (i : Fin n) (j : Fin m) (_ : j ∈ Finset.univ) : Integrable (R i j) :=
    (cut_integral _).1.mul_const _
  have hr' (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (fun z => ∑ j, R i j z) :=
    integrable_finsetSum _ (hr i)
  let hpq (z : ℝ) := (∑ i, P i z) + (∑ j, Q j z)
  have hi : Integrable hpq := (integrable_finsetSum _ hp).add (integrable_finsetSum _ hq)
  have he : (fun z => v (rank x z) (rank y z)) =
      (fun z => hpq z + ∑ i, ∑ j, R i j z) := funext (table_profile hx hy h₀ h₁)
  rw [he]
  refine ⟨hi.add (integrable_finsetSum _ hr'),?_⟩
  rw [integral_add hi (integrable_finsetSum _ hr'),integral_finsetSum _ hr']
  unfold hpq
  rw [integral_add (integrable_finsetSum _ hp) (integrable_finsetSum _ hq),
    integral_finsetSum _ hp,integral_finsetSum _ hq]
  have he' (i : Fin n) : (∫ z, ∑ j, R i j z) = ∑ j, ∫ z, R i j z :=
    integral_finsetSum _ (hr i)
  have hc (p : ℝ) := (cut_integral p).2
  simp only [he',P,Q,R,integral_mul_const,hc,neg_mul,Finset.sum_neg_distrib,value,form]
  ring

end Glass.MixedGrid12
