import Paper.Sections.GroupGeometry
import Paper.Sections.CutField
import Paper.Sections.CutDensity

/-! §8, (8.6) on the actual positive-weight classes.
The class and the masses stay fixed when the time variable is differentiated.
Only values and first derivatives at the chosen instant agree across restriction. -/
noncomputable section
open Set
open scoped Matrix.Norms.Operator
namespace Glass

variable {N : ℕ} {γ w t : ℝ} {H₀ : ℝ → ℝ} {Y : Fin N → ℝ} {a : Fin N}

abbrev groupClass (H₀ : ℝ → ℝ) (w : ℝ) (Y : Fin N → ℝ) (t : ℝ) (a : Fin N) :=
  {j : Fin N // 0 < groupWeight H₀ w Y t a j}

abbrev classWeight (H₀ : ℝ → ℝ) (w : ℝ) (Y : Fin N → ℝ) (t : ℝ) (a : Fin N)
    (s : ℝ) (i j : groupClass H₀ w Y t a) :=
  groupWeight H₀ w Y s i.val j.val

private theorem sum_class (f : Fin N → ℝ)
    (hz : ∀ j, ¬0 < groupWeight H₀ w Y t a j → f j = 0) :
    (∑ j, f j) = ∑ j : groupClass H₀ w Y t a, f j.val := by
  let I := Finset.univ.filter (fun j => 0 < groupWeight H₀ w Y t a j)
  have hI (j : Fin N) : j ∈ I ↔ 0 < groupWeight H₀ w Y t a j := by simp [I]
  exact (Finset.sum_subset I.subset_univ
    (fun j _ hn => hz j (mt (hI j).mpr hn))).symm.trans (Finset.sum_subtype I hI f)

theorem group_class_mass (H₀ : ℝ → ℝ) (w : ℝ) (Y m : Fin N → ℝ) (t : ℝ) (a : Fin N) :
    activeMass (groupWeight H₀ w Y t) m a = ∑ j : groupClass H₀ w Y t a, m j.val := by
  unfold activeMass
  refine (sum_class (a := a) (H₀ := H₀) (w := w) (Y := Y) (t := t) _
    (fun j hn => ite_eq_right hn)).trans ?_
  exact Finset.sum_congr rfl fun j _ => ite_eq_left j.property

theorem group_class_mass_le (H₀ : ℝ → ℝ) (w : ℝ) (Y : Fin N → ℝ)
    (t : ℝ) (a : Fin N) {m : Fin N → ℝ} (hm : ∀ j, 0 ≤ m j) :
    activeMass (groupWeight H₀ w Y t) m a ≤ ∑ j, m j :=
  Finset.sum_le_sum fun j _ => by split <;> simp [hm]

private theorem class_outside (hc : IsCutProfile H₀) (hw : 0 < w)
    (i : groupClass H₀ w Y t a) (j : Fin N) (hn : ¬0 < groupWeight H₀ w Y t a j) :
    groupWeight H₀ w Y t i.val j = 0 ∧
    deriv (fun s => groupWeight H₀ w Y s i.val j) t = 0 :=
  group_cross_zero hc hw (fun h => hn ((group_equivalence hc hw Y t).trans i.property h))

theorem group_blend (hc : IsCutProfile H₀) (hw : 0 < w)
    (m : Fin N → ℝ) (i : groupClass H₀ w Y t a) :
    blendMass (groupWeight H₀ w Y t) m i.val =
      blendMass (classWeight H₀ w Y t a t) (fun j => m j.val) i := by
  exact sum_class (a := a) (H₀ := H₀) (w := w) (Y := Y) (t := t)
    (fun j => groupWeight H₀ w Y t i.val j * m j)
    (fun j hn => by rw [(class_outside hc hw i j hn).1, zero_mul])

private theorem class_rate_sum (hc : IsCutProfile H₀) (hw : 0 < w)
    (m : Fin N → ℝ) (i : groupClass H₀ w Y t a) :
    (∑ j, deriv (fun s => groupWeight H₀ w Y s i.val j) t * m j) =
      ∑ j : groupClass H₀ w Y t a, deriv (fun s => classWeight H₀ w Y t a s i j) t * m j.val :=
  sum_class (a := a) (H₀ := H₀) (w := w) (Y := Y) (t := t)
    (fun j => deriv (fun s => groupWeight H₀ w Y s i.val j) t * m j)
    (fun j hn => by rw [(class_outside hc hw i j hn).2, zero_mul])

theorem group_blend_deriv (hc : IsCutProfile H₀) (hw : 0 < w)
    (m : Fin N → ℝ) (i : groupClass H₀ w Y t a) :
    deriv (fun s => blendMass (groupWeight H₀ w Y s) m i.val) t =
      deriv (fun s => blendMass (classWeight H₀ w Y t a s) (fun j => m j.val) i) t := by
  have hd (j : Fin N) := (groupWeight_smooth hc w Y i.val j).differentiable (by simp) t
  have hl := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hd j).hasDerivAt.mul_const (m j))
  have hr := HasDerivAt.fun_sum (u := Finset.univ)
    (fun (j : groupClass H₀ w Y t a) _ => (hd j.val).hasDerivAt.mul_const (m j.val))
  exact hl.deriv.trans ((class_rate_sum hc hw m i).trans hr.deriv.symm)

theorem group_cut_deriv (hg : 1 < γ) (hc : IsCutProfile H₀) (hw : 0 < w)
    (m : Fin N → ℝ) (i : groupClass H₀ w Y t a) :
    deriv (fun s => shockField γ (-1) (blendMass (groupWeight H₀ w Y s) m i.val)) t =
      deriv (fun s => shockField γ (-1)
        (blendMass (classWeight H₀ w Y t a s) (fun j => m j.val) i)) t := by
  have hd (j : Fin N) := (groupWeight_smooth hc w Y i.val j).differentiable (by simp) t
  rw [cut_speed_deriv hg (p := groupWeight H₀ w Y) m i.val t hd,
    cut_speed_deriv hg (p := classWeight H₀ w Y t a) _ i t (fun j => hd j.val),
    class_rate_sum hc hw m i, group_blend hc hw m i]

/-- Both group estimates, with the full array inside the left-hand fields. -/
theorem group_cut (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {H₀ : ℝ → ℝ} {w : ℝ}, IsCutProfile H₀ → 0 < w →
    ∀ (Y m : Fin N → ℝ) (t : ℝ) (a : Fin N), (∀ i, 0 ≤ m i) →
    let p := groupWeight H₀ w Y
    let M := activeMass (p t) m a
    let I := groupClass H₀ w Y t a
    M ≤ 1 →
      (∑ i : I, m i.val * ‖deriv (fun s => shockField γ (-1)
        (blendMass (p s) m i.val)) t‖) ≤
        C*M*(∑ i : I, ∑ j : I, if i < j then
          m i.val*m j.val*|deriv (fun s => p s i.val j.val) t| else 0) ∧
      (∑ i : I, m i.val * ‖shockField γ (-1) (blendMass (p t) m i.val) -
        shockField γ (-1) M‖) ≤
        C*M*(∑ i : I, ∑ j : I, if i < j then
          m i.val*m j.val*|p t i.val j.val - 1| else 0) := by
  obtain ⟨K, hK, h⟩ := shock_cut hg
  refine ⟨2*K, by positivity, ?_⟩
  intro N H₀ w hc hw Y m t a hm p M I hM
  have hp (i j : I) : p t i.val j.val ∈ Icc (0:ℝ) 1 := by
    by_cases he : i.val = j.val
    · simp [p, groupWeight, cutArray, he]
    simp only [p, groupWeight, cutArray, ite_eq_right he]
    exact cutWeight_range hc w _ t
  obtain ⟨hr, hd⟩ := h (fun i : I => m i.val) M (classWeight H₀ w Y t a) t
    (fun i => hm i.val) (group_class_mass H₀ w Y m t a).symm hM hp
    (fun s i j => groupWeight_symm H₀ w Y s i.val j.val)
    (fun s i => by simp [classWeight, groupWeight, cutArray])
    (fun i j => (groupWeight_smooth hc w Y i.val j.val).differentiable (by simp) t)
  constructor
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hr
    exact congrArg (fun z : GasMatrix => m i.val * ‖z‖) (group_cut_deriv hg hc hw m i)
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hd
    exact congrArg (fun z : ℝ => m i.val * ‖shockField γ (-1) z - shockField γ (-1) M‖)
      (group_blend hc hw m i)

end Glass
