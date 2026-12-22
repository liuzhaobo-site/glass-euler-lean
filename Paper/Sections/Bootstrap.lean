import Paper.Sections.Schedule
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Distinct dyadic launches (§9) and the continuity step in Lemma 8.1. -/
noncomputable section
open Set Finset
namespace Glass

private theorem start_ne_of_lt {i j : ℕ} (hij : i < j) (H : ℝ) (k l : ℤ) :
    startD H i k ≠ startD H j l := by
  obtain ⟨z, hz⟩ := start_lattice hij H k
  intro h
  rw [hz, startD, add_right_inj] at h
  have he := mul_left_cancel₀ (by positivity : (32 : ℝ) / 2 ^ j ≠ 0) h
  have he' : (2 : ℝ) * z = 2 * l + 7 := by linarith
  have hz' : (2 : ℤ) * z = 2 * l + 7 := by exact_mod_cast he'
  omega

/-- Distinct generation/cell pairs cannot share their initial position,
including when either cell number is negative. -/
theorem startD_ne {i j : ℕ} {k l : ℤ} (H : ℝ) (hne : i ≠ j ∨ k ≠ l) :
    startD H i k ≠ startD H j l := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact start_ne_of_lt hij H k l
  · intro h
    rw [startD, startD, add_right_inj] at h
    have he := mul_left_cancel₀ (by positivity : (32 : ℝ) / 2 ^ i ≠ 0) h
    have hkl : k = l := by exact_mod_cast (add_right_cancel he)
    exact (hne.resolve_left (not_not.mpr rfl)) hkl
  · exact (start_ne_of_lt hji H l k).symm

theorem dyadic_index_separation {i j n : ℕ} (hi : i < n) (hj : j < n)
    {H x y : ℝ} (hne : i ≠ j ∨ ⌊2 ^ i * x⌋ ≠ ⌊2 ^ j * y⌋) :
    32 / (2 : ℝ) ^ n ≤ |dyadic H i x - dyadic H j y| :=
  dyadic_separation hi hj (startD_ne H hne)

theorem startD_separation {i j n : ℕ} (hi : i < n) (hj : j < n)
    {H : ℝ} {k l : ℤ} (hne : i ≠ j ∨ k ≠ l) :
    32 / (2 : ℝ) ^ n ≤ |startD H i k - startD H j l| := by
  have eq (m : ℕ) (r : ℤ) : dyadic H m (r / (2 : ℝ) ^ m) = startD H m r := by
    unfold dyadic
    rw [mul_div_cancel₀ _ (by positivity), Int.floor_intCast]
  rw [← eq, ← eq j l]
  apply dyadic_separation hi hj
  rw [eq, eq]
  exact startD_ne H hne

/-- An improvement under the temporary upper bound prevents a first
crossing of the barrier, even if B is not assumed monotone. -/
theorem mass_bootstrap {T V C : ℝ} {B : ℝ → ℝ} (hV : 0 < V) (_hC : 0 ≤ C)
    (hsmall : C * V < 1) (hB : ContinuousOn B (Icc 0 T)) (h₀ : B 0 ≤ V)
    (himp : ∀ t ∈ Icc 0 T, B t ≤ 2 * V → B t ≤ V + C * V ^ 2) :
    ∀ t ∈ Icc 0 T, B t ≤ V + C * V ^ 2 := by
  intro t ht
  apply himp t ht
  by_contra! h
  have hs : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨s, hst, he⟩ := intermediate_value_Icc ht.1 (hB.mono hs)
    (show 2 * V ∈ Icc (B 0) (B t) from ⟨by linarith, h.le⟩)
  have hi := himp s (hs hst) he.le
  linarith only [hi, he, mul_lt_mul_of_pos_right hsmall hV]

/-- Maximum of a single continuous mass on the elapsed time interval. -/
def runningMass (m : ℝ → ℝ) (t : ℝ) := sSup (m '' Icc 0 t)

theorem runningMass_attains {m : ℝ → ℝ} {T t : ℝ}
    (hm : ContinuousOn m (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ∃ x ∈ Icc (0 : ℝ) t, runningMass m t = m x ∧ ∀ y ∈ Icc (0 : ℝ) t, m y ≤ m x :=
  isCompact_Icc.exists_sSup_image_eq_and_ge (nonempty_Icc.mpr ht.1)
    (hm.mono (Icc_subset_Icc_right ht.2))

theorem runningMass_continuous {m : ℝ → ℝ} {T : ℝ} (hm : ContinuousOn m (Icc 0 T)) :
    ContinuousOn (runningMass m) (Icc 0 T) := by
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hm) ε hε
  have hleft (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T)
      (hd : dist s t < δ) : runningMass m s - runningMass m t < ε := by
    obtain ⟨x, hx, he, _⟩ := runningMass_attains hm hs
    obtain ⟨y, _, he', hy⟩ := runningMass_attains hm ht
    have hxT : x ∈ Icc 0 T := Icc_subset_Icc_right hs.2 hx
    have hmin : min x t ∈ Icc 0 t := ⟨le_min hx.1 ht.1, min_le_right _ _⟩
    have hd' : dist x (min x t) < δ := by
      rcases le_total x t with hxt | htx
      · rwa [min_eq_left hxt, dist_self]
      · rw [min_eq_right htx, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htx)]
        exact (sub_le_sub hx.2 (le_refl t)).trans_lt ((le_abs_self _).trans_lt
          (show |s - t| < δ by rwa [Real.dist_eq] at hd))
    have heps := h x hxT _ (Icc_subset_Icc_right ht.2 hmin) hd'
    rw [Real.dist_eq] at heps
    rw [he, he']
    exact (sub_le_sub_left (hy _ hmin) _).trans_lt ((le_abs_self _).trans_lt heps)
  refine ⟨δ, hδ, ?_⟩
  intro s hs t ht hd
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hleft t ht s hs ((dist_comm _ _).trans_lt hd)],
    hleft s hs t ht hd⟩

theorem mass_sum_bootstrap {ι : Type*} [Fintype ι] {m : ι → ℝ → ℝ} {T V C : ℝ}
    (hm : ∀ i, ContinuousOn (m i) (Icc 0 T))
    (hV : 0 < V) (hC : 0 ≤ C) (hsmall : C * V < 1) (h₀ : ∑ i, m i 0 ≤ V)
    (himp : ∀ t ∈ Icc 0 T, ∑ i, runningMass (m i) t ≤ 2 * V →
      ∑ i, runningMass (m i) t ≤ V + C * V ^ 2) :
    ∀ t ∈ Icc 0 T, ∑ i, runningMass (m i) t ≤ V + C * V ^ 2 := by
  refine mass_bootstrap (B := fun t => ∑ i, runningMass (m i) t)
    hV hC hsmall (continuousOn_finsetSum _ fun i _ => runningMass_continuous (hm i)) ?_ himp
  simpa [runningMass] using h₀

open MeasureTheory

/-- Scalar variation of constants for an integrable, time-dependent rate. The
second term transports every source, including births, from its own time x.
Absolute continuity allows changes of the equation at launch times. -/
theorem mass_variation {m r b : ℝ → ℝ} {s t : ℝ}
    (hm : AbsolutelyContinuousOnInterval m s t) (hr : IntervalIntegrable r volume s t)
    (he : ∀ᵐ x : ℝ, x ∈ uIcc s t → deriv m x = r x * m x + b x) :
    m t = Real.exp (∫ y in s..t, r y) * m s +
      ∫ x in s..t, Real.exp (∫ y in x..t, r y) * b x := by
  let A (x : ℝ) := -(∫ y in t..x, r y)
  have ha : AbsolutelyContinuousOnInterval A s t :=
    (hr.absolutelyContinuousOnInterval_intervalIntegral (c := t) (by simp)).neg
  obtain ⟨M, hM⟩ := ha.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_Icc (-M) M) isCompact_Icc
  have hf : AbsolutelyContinuousOnInterval (Real.exp ∘ A) s t :=
    hK.comp_absolutelyContinuousOnInterval
      (fun x hx => abs_le.mp (by simpa [Real.norm_eq_abs] using hM x hx)) ha
  have hi : (∫ x in s..t, Real.exp (∫ y in x..t, r y) * b x) =
      Real.exp (A t) * m t - Real.exp (A s) * m s := by
    refine Eq.trans ?_ (hf.integral_deriv_mul_eq_sub hm)
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hr.ae_hasDerivAt_integral, he] with x hd hmx hx
    have hx' : x ∈ uIcc s t := uIoc_subset_uIcc hx
    have had : HasDerivAt A (-r x) x := (hd hx' t (by simp)).neg
    have hfd : HasDerivAt (Real.exp ∘ A) (Real.exp (A x) * -r x) x := had.exp
    have hax : (∫ y in x..t, r y) = A x := intervalIntegral.integral_symm _ _
    rw [hax, hfd.deriv, Function.comp_apply, hmx hx']
    ring
  have ht : A t = 0 := by simp [A]
  have hs : A s = ∫ y in s..t, r y := (intervalIntegral.integral_symm _ _).symm
  rw [hi, ht, hs, Real.exp_zero, one_mul]
  ring

/-- Bounds for the amplification of every ordinary birth, including one at
either endpoint. The input is the L¹ estimate obtained by transversality. -/
theorem birth_factors {r : ℝ → ℝ} {s t C V : ℝ}
    (hr : IntervalIntegrable r volume s t) (h : (∫ y in s..t, |r y|) ≤ C * V) :
    ∀ x ∈ Icc s t, Real.exp (∫ y in x..t, r y) ∈
      Icc (Real.exp (-(C * V))) (Real.exp (C * V)) := by
  intro x hx
  have hi : |∫ y in x..t, r y| ≤ C * V :=
    (intervalIntegral.abs_integral_le_integral_abs hx.2).trans
      ((intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
        (Filter.Eventually.of_forall fun y => abs_nonneg (r y)) hr.abs).trans h)
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hi).1, Real.exp_le_exp.mpr (abs_le.mp hi).2⟩

/-- A nonpositive charge may occur on compensating leaves. -/
theorem principal_mass_upper {m r : ℝ → ℝ} {s t C V : ℝ} (hst : s ≤ t)
    (hm : AbsolutelyContinuousOnInterval m s t) (h₀ : 0 ≤ m s)
    (hr : IntervalIntegrable r volume s t) (h : (∫ y in s..t, |r y|) ≤ C * V)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc s t → deriv m x ≤ r x * m x) :
    m t ≤ Real.exp (C * V) * m s := by
  let b (x : ℝ) := deriv m x - r x * m x
  have hv := mass_variation (b := b) hm hr (Filter.Eventually.of_forall
    fun x _ => by dsimp [b]; ring)
  have hi : (∫ x in s..t, Real.exp (∫ y in x..t, r y) * b x) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst]
    apply integral_nonpos_of_ae
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [hd] with x hx hxt
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hx (Ioc_subset_Icc_self hxt)))
  exact hv.le.trans ((add_le_of_nonpos_right hi).trans (mul_le_mul_of_nonneg_right
    (birth_factors hr h s (left_mem_Icc.mpr hst)).2 h₀))

/-- The lower half of (8.4) for a principal label without charges. -/
theorem principal_mass_lower {m r : ℝ → ℝ} {s t C V : ℝ} (hst : s ≤ t)
    (hm : AbsolutelyContinuousOnInterval m s t) (h₀ : 0 ≤ m s)
    (hr : IntervalIntegrable r volume s t) (h : (∫ y in s..t, |r y|) ≤ C * V)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc s t → r x * m x ≤ deriv m x) :
    Real.exp (-(C * V)) * m s ≤ m t := by
  let b (x : ℝ) := deriv m x - r x * m x
  have hv := mass_variation (b := b) hm hr (Filter.Eventually.of_forall
    fun x _ => by dsimp [b]; ring)
  have hi : 0 ≤ ∫ x in s..t, Real.exp (∫ y in x..t, r y) * b x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hst
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hd] with x hx hxt
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hx hxt))
  exact (mul_le_mul_of_nonneg_right (birth_factors hr h s
    (left_mem_Icc.mpr hst)).1 h₀).trans ((le_add_of_nonneg_right hi).trans hv.ge)

end Glass
