import Paper.Sections.Waiting
import Paper.Sections.WaitConst

/-! Testing the half-plane to the left of a straight moving front.
The line may enter or leave the spatial interval during the test. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace Glass

def front (s a : ℝ) (t x : ℝ) : ℝ := if x < a+s*t then 1 else 0

variable {L T : ℝ} {φ : Test}

theorem front_measurable (s a : ℝ) :
    Measurable (fun z : ℝ × ℝ => front s a z.1 z.2) :=
  Measurable.ite (measurableSet_lt measurable_snd
    (measurable_const.add (measurable_const.mul measurable_fst))) measurable_const measurable_const

theorem front_norm_le (s a t x : ℝ) : ‖front s a t x‖ ≤ 1 := by
  unfold front
  split <;> simp

theorem front_dir_integrable (hφ : IsTest L T φ) (s a : ℝ) (v : ℝ × ℝ) :
    IntegrableOn (fun z => front s a z.1 z.2 * fderiv ℝ φ z v) (strip L T) := by
  have hd : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((hd.integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ v)).bdd_mul
    (front_measurable s a).aestronglyMeasurable
    (Eventually.of_forall fun z => front_norm_le s a z.1 z.2)).integrableOn

theorem front_integrable (hφ : IsTest L T φ) (s a E Q : ℝ) :
    IntegrableOn (fun z => front s a z.1 z.2 *
      (E * fderiv ℝ φ z (1,0) + Q * fderiv ℝ φ z (0,1))) (strip L T) := by
  refine (((front_dir_integrable hφ s a (1,0)).const_mul E).add
    ((front_dir_integrable hφ s a (0,1)).const_mul Q)).congr ?_
  filter_upwards with z
  simp only [Pi.add_apply]
  ring

/-- A finite rectangle suffices after translating the spatial variable
because the test vanishes for nonpositive spatial coordinates. -/
private theorem front_change (hφ : IsTest L T φ) {s a b : ℝ}
    (hb : b ≤ a) (hl : ∀ t ∈ Ioo 0 T, b + s*t ≤ 0) (v : ℝ × ℝ) :
    (∫ z in strip L T, front s a z.1 z.2 * fderiv ℝ φ z v) =
      ∫ t in Ioo (0:ℝ) T, ∫ y in Ioo b a, fderiv ℝ φ (t,y+s*t) v := by
  have hi := front_dir_integrable hφ s a v
  rw [Measure.volume_eq_prod,strip] at hi ⊢
  rw [setIntegral_prod _ hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  let F := fun x => front s a t x * fderiv ℝ φ (t,x) v
  have hz (x : ℝ) (hx : x ∉ Ioo 0 L) : F x = 0 := by
    have hs : (t,x) ∉ tsupport φ := fun h => hx (hφ.2.2 h).2
    unfold F
    rw [fderiv_of_notMem_tsupport ℝ hs, zero_apply, mul_zero]
  have hz' (x : ℝ) (hx : x ∉ Ioo (b+s*t) (a+s*t)) : F x = 0 := by
    by_cases h : x < a+s*t
    · exact hz x (fun hy => hx ⟨(hl t ht).trans_lt hy.1,h⟩)
    · simp only [F,front,ite_eq_right h,zero_mul]
  change (∫ x in Ioo (0:ℝ) L, F x) = ∫ y in Ioo b a, fderiv ℝ φ (t,y+s*t) v
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  calc
    _ = ∫ x in Ioo (b+s*t) (a+s*t), fderiv ℝ φ (t,x) v := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      simp only [F,front,ite_eq_left hx.2,one_mul]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (add_le_add_left hb (s*t)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb]
      exact (intervalIntegral.integral_comp_add_right (fun x => fderiv ℝ φ (t,x) v) (s*t)).symm

private theorem front_tangent (hT : 0 < T) (hφ : IsTest L T φ) {s a b : ℝ}
    (hb : b ≤ a) (hl : ∀ t ∈ Ioo 0 T, b + s*t ≤ 0) :
    (∫ z in strip L T, front s a z.1 z.2 * fderiv ℝ φ z (1,s)) = 0 := by
  rw [front_change hφ hb hl]
  let F := fun z : ℝ × ℝ => fderiv ℝ φ (z.1,z.2+s*z.1) (1,s)
  have hd : Continuous (fun z => fderiv ℝ φ z (1,s)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : Continuous F :=
    hd.comp (continuous_fst.prodMk (continuous_snd.add (continuous_const.mul continuous_fst)))
  have hi : Integrable F ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo b a))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_integral_swap (f := fun t y => F (t,y)) hi]
  have hz (y : ℝ) : (∫ t in Ioo (0:ℝ) T, F (t,y)) = 0 := by
    have hcont : Continuous (fun t => F (t,y)) := hc.comp (continuous_id.prodMk continuous_const)
    have hf (t : ℝ) : HasDerivAt (fun r => φ (r,y+s*r)) (F (t,y)) t := by
      have hm : HasDerivAt (fun r => y+s*r) s t := by
        simpa using (((hasDerivAt_id' t).const_mul s).const_add y)
      exact (hφ.1.differentiable (by simp) (t,y+s*t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk hm)
    have h₀ : φ (0,y+s*0) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl (0:ℝ)) (hφ.2.2 h).1.1)
    have h₁ : φ (T,y+s*T) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl T) (hφ.2.2 h).1.2)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
        (hcont.intervalIntegrable _ _), h₀,h₁,sub_zero]
  simp only [hz,integral_zero]

private theorem front_normal (hφ : IsTest L T φ) {s a b : ℝ}
    (hb : b ≤ a) (hl : ∀ t ∈ Ioo 0 T, b + s*t ≤ 0) :
    (∫ z in strip L T, front s a z.1 z.2 * fderiv ℝ φ z (0,1)) =
      ∫ t in Ioo (0:ℝ) T, φ (t,a+s*t) := by
  rw [front_change hφ hb hl]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hd : Continuous (fun z => fderiv ℝ φ z (0,1)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : Continuous (fun y => fderiv ℝ φ (t,y+s*t) (0,1)) :=
    hd.comp (continuous_const.prodMk (continuous_id.add continuous_const))
  have hf (y : ℝ) : HasDerivAt (fun r => φ (t,r+s*t)) (fderiv ℝ φ (t,y+s*t) (0,1)) y :=
    (hφ.1.differentiable (by simp) (t,y+s*t)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y t).prodMk ((hasDerivAt_id' y).add_const (s*t)))
  have hz : φ (t,b+s*t) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (not_lt.mpr (hl t ht)) (hφ.2.2 h).2.1)
  change (∫ y in Ioo b a, fderiv ℝ φ (t,y+s*t) (0,1)) = φ (t,a+s*t)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
      (hc.intervalIntegrable _ _),hz,sub_zero]

theorem front_integral (_hL : 0 < L) (hT : 0 < T) (hφ : IsTest L T φ) (s a E Q : ℝ) :
    (∫ z in strip L T, front s a z.1 z.2 *
      (E * fderiv ℝ φ z (1,0) + Q * fderiv ℝ φ z (0,1))) =
      (Q - s*E) * ∫ t in Ioo (0:ℝ) T, φ (t,a+s*t) := by
  let b := min a (-(|s| * T))
  have hb : b ≤ a := min_le_left _ _
  have hl (t : ℝ) (ht : t ∈ Ioo 0 T) : b + s*t ≤ 0 := by
    have hu : s*t ≤ |s| * T := mul_le_mul (le_abs_self _) ht.2.le ht.1.le (abs_nonneg _)
    exact (add_le_add (min_le_right a (-(|s| * T))) hu).trans_eq (neg_add_cancel _)
  have hi := (front_dir_integrable hφ s a (1,s)).const_mul E
  have hj := (front_dir_integrable hφ s a (0,1)).const_mul (Q-s*E)
  have he (z : ℝ × ℝ) : fderiv ℝ φ z (1,s) =
      fderiv ℝ φ z (1,0) + s * fderiv ℝ φ z (0,1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  calc
    _ = ∫ z in strip L T, E * (front s a z.1 z.2 * fderiv ℝ φ z (1,s)) +
        (Q-s*E) * (front s a z.1 z.2 * fderiv ℝ φ z (0,1)) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [he z]
      ring
    _ = _ := by
      rw [integral_add hi hj,integral_const_mul,integral_const_mul,
        front_tangent hT hφ hb hl, front_normal hφ hb hl, mul_zero,zero_add]

def frontPath (s a : ℝ) (u v : State) : Path :=
  fun t x => if x < a+s*t then u else v

/-- A two-state test pairing splits into the constant right state and
the jump contribution along the line. -/
theorem front_weak (hL : 0 < L) (hT : 0 < T) (hφ : IsTest L T φ)
    (s a : ℝ) (u v : State) (E Q : State → ℝ) :
    weak L T (frontPath s a u v) E Q φ = weak L T (fun _ => const v) E Q φ +
      (Q u - Q v - s*(E u - E v)) * ∫ t in Ioo (0:ℝ) T, φ (t,a+s*t) := by
  have hi (w : ℝ × ℝ) : IntegrableOn (fun z => fderiv ℝ φ z w) (strip L T) :=
    (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ w)).integrableOn
  have hj : IntegrableOn (fun z => E v * fderiv ℝ φ z (1,0) +
      Q v * fderiv ℝ φ z (0,1)) (strip L T) :=
    ((hi (1,0)).const_mul _).add ((hi (0,1)).const_mul _)
  have hk := front_integrable hφ s a (E u - E v) (Q u - Q v)
  unfold weak const
  rw [← front_integral hL hT hφ s a (E u - E v) (Q u - Q v), ← integral_add hj hk]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z.2 < a + s*z.1
  · simp only [frontPath,front,ite_eq_left h]
    ring
  · simp only [frontPath,front,ite_eq_right h,zero_mul,add_zero]

/-- The Rankine–Hugoniot equation and all scalar entropy jump inequalities
give admissibility of a straight two-state front. -/
theorem front_admissible {γ L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u v : State} (hu : Physical γ u) (hv : Physical γ v) {s : ℝ} (a : ℝ)
    (hr : flux γ u - flux γ v = s • (u - v))
    (he : ∀ E Q, EntropyPair γ E Q → s*(E u - E v) ≤ Q u - Q v) :
    Admissible γ L T (frontPath s a u v) := by
  have hconst := constant_admissible hL hT hv
  have hm : Measurable (fun z : ℝ × ℝ => frontPath s a u v z.1 z.2) :=
    Measurable.ite (measurableSet_lt measurable_snd
      (measurable_const.add (measurable_const.mul measurable_fst))) measurable_const measurable_const
  refine ⟨hm.aestronglyMeasurable,⟨{u,v},isCompact_singleton.insert u,
    insert_subset hu (singleton_subset_iff.mpr hv),?_⟩,?_,?_⟩
  · intro t _
    filter_upwards with x
    unfold frontPath
    split <;> simp
  · intro i φ hφ
    have hc : flux γ u i - flux γ v i = s * (u i - v i) :=
      congrArg (fun w : State => w i) hr
    rw [front_weak hL hT hφ, hconst.2.2.1 i φ hφ, hc, sub_self, zero_mul, add_zero]
  intro E Q hp φ hφ hn
  rw [front_weak hL hT hφ]
  exact add_nonneg (hconst.2.2.2 E Q hp φ hφ hn)
    (mul_nonneg (sub_nonneg.mpr (he E Q hp)) (integral_nonneg (fun _ => hn _)))

end Glass
