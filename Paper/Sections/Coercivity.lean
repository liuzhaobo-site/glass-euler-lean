import Paper.Sections.EntropyPair

/-! §3.2. Uniform coercivity of relative entropy on physical compact sets. -/
open Real Set
namespace Glass

private theorem log_gap {R x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxR : x ≤ R) (hyR : y ≤ R) :
    (4 * R ^ 2)⁻¹ * (y - x) ^ 2 ≤ log x - log y + x⁻¹ * (y - x) := by
  have hR := hx.trans_le hxR
  let r := √(y / x)
  have hr : 0 < r := sqrt_pos.mpr (div_pos hy hx)
  have he : r ^ 2 = y / x := sq_sqrt (div_pos hy hx).le
  have he' : r ^ 2 * x = y := (eq_div_iff hx.ne').mp he
  have hx' : x * r ≤ R := by
    apply (sq_le_sq₀ (mul_pos hx hr).le hR.le).mp
    calc
      (x * r) ^ 2 = x * y := by linear_combination x * he'
      _ ≤ R * R := mul_le_mul hxR hyR hy.le hR.le
      _ = R ^ 2 := (sq R).symm
  have hlog := log_le_sub_one_of_pos hr
  unfold r at hlog
  rw [log_sqrt (div_pos hy hx).le, log_div hy.ne' hx.ne'] at hlog
  have hr' : x⁻¹ * (y - x) = r ^ 2 - 1 := by
    rw [he]
    field_simp
  calc
    (4 * R ^ 2)⁻¹ * (y - x) ^ 2 ≤ (r - 1) ^ 2 := by
      rw [← div_eq_inv_mul, div_le_iff₀ (by positivity),
        show y - x = (r - 1) * (x * r + x) by linear_combination -he', mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc
        (x * r + x) ^ 2 ≤ (R + R) ^ 2 :=
          (sq_le_sq₀ (by positivity) (by positivity)).mpr (add_le_add hx' hxR)
        _ = 4 * R ^ 2 := by ring
    _ ≤ log x - log y + x⁻¹ * (y - x) := by
      rw [hr']
      unfold r
      linarith only [hlog]

private theorem state_norm_bound {u v : State} {R : ℝ}
    (hu : ‖u 1‖ ≤ R) (hv : ‖v 1‖ ≤ R) :
    ‖v - u‖ ^ 2 ≤ (v 0 - u 0) ^ 2 + 2 * (internalEnergy v - internalEnergy u) ^ 2
      + (1 + 2 * R ^ 2) * (v 1 - u 1) ^ 2 := by
  have havg : |(v 1 + u 1) / 2| ≤ R := by
    rw [Real.norm_eq_abs] at hu hv
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
    linarith only [abs_add_le (v 1) (u 1), hu, hv]
  have hb : ((v 1 + u 1) / 2) ^ 2 ≤ R ^ 2 := by
    simpa using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans havg)).mpr havg
  let d := internalEnergy v - internalEnergy u
  let w := (v 1 + u 1) / 2 * (v 1 - u 1)
  have hw : w ^ 2 ≤ R ^ 2 * (v 1 - u 1) ^ 2 := by
    unfold w
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have he : v 2 - u 2 = d + w := by unfold d w internalEnergy; ring
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 + (v 2 - u 2) ^ 2 ≤
    (v 0 - u 0) ^ 2 + 2 * d ^ 2 + (1 + 2 * R ^ 2) * (v 1 - u 1) ^ 2
  rw [he]
  linarith only [hw, sq_nonneg (d - w)]

/-- Uniform quadratic lower bound on the relative entropy for any two
points in K. The segment joining the points need not lie in K. -/
theorem entropy_coercive {γ : ℝ} (hγ : 1 < γ) {K : Set State}
    (hK : IsCompact K) (hphys : K ⊆ {u | Physical γ u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ K, ∀ v ∈ K,
      c * ‖v - u‖ ^ 2 ≤ entropy γ u - entropy γ v + fderiv ℝ (entropy γ) u (v - u) := by
  have hc (i : Fin 3) : Continuous (fun u : State => u i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hc 0).continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc 1).continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn internal_smooth.continuous.continuousOn
  let R := max 1 (max A (max B D))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have ht (u : State) (hu : u ∈ K) : u 0 ≤ R :=
    (le_abs_self _).trans ((hA u hu).trans (le_max_of_le_right (le_max_left _ _)))
  have hv (u : State) (hu : u ∈ K) : ‖u 1‖ ≤ R :=
    (hB u hu).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hi (u : State) (hu : u ∈ K) : internalEnergy u ≤ R :=
    (le_abs_self _).trans ((hD u hu).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
  let a := (4 * R ^ 2)⁻¹
  let c := min ((γ - 1) * a) (min (a / 2) ((2 * R)⁻¹ / (1 + 2 * R ^ 2)))
  have ha : 0 < a := by unfold a; positivity
  have hg := sub_pos.mpr hγ
  have hpos : 0 < c := by unfold c; positivity
  refine ⟨c, hpos, ?_⟩
  intro u hu v hv'
  obtain ⟨htu, heu⟩ := (physical_internal hγ).mp (hphys hu)
  obtain ⟨htv, hev⟩ := (physical_internal hγ).mp (hphys hv')
  have hτ := log_gap htu htv (ht u hu) (ht v hv')
  have he := log_gap heu hev (hi u hu) (hi v hv')
  have h₁ : c ≤ (γ - 1) * a := min_le_left _ _
  have h₂ : c ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : c * (1 + 2 * R ^ 2) ≤ (2 * internalEnergy u)⁻¹ := by
    refine le_trans ?_ (one_div_le_one_div_of_le (by positivity : 0 < 2 * internalEnergy u)
      (mul_le_mul_of_nonneg_left (hi u hu) (by norm_num)) |>.trans_eq (one_div _))
    rw [one_div]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have h₄ : (2 * internalEnergy u)⁻¹ = (internalEnergy u)⁻¹ / 2 := by field_simp
  have hid : v 2 - u 2 - u 1 * (v 1 - u 1) =
      internalEnergy v - internalEnergy u + (v 1 - u 1) ^ 2 / 2 := by
    unfold internalEnergy
    ring
  refine (mul_le_mul_of_nonneg_left (state_norm_bound (hv u hu) (hv v hv')) hpos.le).trans ?_
  rw [entropy_log hγ (hphys hu), entropy_log hγ (hphys hv'),
    entropy_fderiv_apply hγ (hphys hu)]
  change _ ≤ _ + ((γ - 1) * (u 0)⁻¹ * (v 0 - u 0) +
    (internalEnergy u)⁻¹ * (v 2 - u 2 - u 1 * (v 1 - u 1)))
  rw [hid]
  rw [h₄] at h₃
  change a * _ ≤ _ at hτ he
  linarith only [mul_le_mul_of_nonneg_left hτ hg.le, he,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v 0 - u 0)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (internalEnergy v - internalEnergy u)),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (v 1 - u 1))]

end Glass
