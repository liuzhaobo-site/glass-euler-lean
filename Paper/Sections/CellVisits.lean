import Paper.Sections.CutWeight
import Paper.Sections.LeafShape
import Paper.Sections.Speed

/-! §9, (9.2)–(9.3). A contributing pair sees only a short time window.
The cell centres can be any finite separated family, in any order. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped NNReal
namespace Glass

variable {ι : Type*} {w H gap : ℝ} {y : ι → ℝ} {H₀ φ Y : ℝ → ℝ}

/-- A sharp one-dimensional packing estimate. -/
private theorem separated_span (hy : ∀ i j, i ≠ j → w ≤ |y i - y j|)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ j ∈ s, (s.card : ℝ) * w ≤ y i - y j + w := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image y hs
  by_cases h : (s.erase j).Nonempty
  · obtain ⟨i,hi,k,hk,hc⟩ := ih _ (Finset.erase_ssubset hj) h
    have hkj := Finset.mem_erase.mp hk
    have hw := hy k j hkj.1
    rw [abs_of_nonneg (sub_nonneg.mpr (hmin k hkj.2))] at hw
    refine ⟨i,(Finset.mem_erase.mp hi).2,j,hj,?_⟩
    rw [← Finset.card_erase_add_one hj,Nat.cast_add,Nat.cast_one]
    linarith
  · refine ⟨j,hj,j,hj,?_⟩
    rw [← Finset.card_erase_add_one hj,Finset.not_nonempty_iff_eq_empty.mp h]
    simp

/-- The speed bound needed below follows from the trial-band assumptions. -/
theorem cell_lipschitz {K : ℝ≥0} (hY : LipschitzOnWith K Y (Icc 0 H))
    (hv : InSpeedBand H .a Y) : LipschitzOnWith 2 Y (Icc 0 H) := by
  let Z := fun _ : ℝ => (0:ℝ)
  have hz : LipschitzOnWith 0 Z (Icc 0 H) := by
    exact LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp [Z]
  have h (s t : ℝ) (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
      |Y s - Y t| ≤ 2 * |s-t| := by
    have h₁ := secant_of_ae_speed (g := 0) hY hz (by
      filter_upwards [hv] with x hx
      obtain ⟨u,hu,hd⟩ := hx
      exact ⟨u,0,hd,hasDerivAt_const _ _,by linarith [show 1/2 ≤ u from hu.1]⟩) s hs t ht hst
    have h₂ := secant_of_ae_speed (g := -2) hz hY (by
      filter_upwards [hv] with x hx
      obtain ⟨u,hu,hd⟩ := hx
      exact ⟨0,u,hasDerivAt_const _ _,hd,by linarith [show u ≤ 2 from hu.2]⟩) s hs t ht hst
    dsimp only [Z] at h₁ h₂
    rw [abs_of_nonpos (sub_nonpos.mpr hst),abs_le]
    constructor <;> linarith
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simp only [Real.dist_eq,NNReal.coe_ofNat]
  rcases le_total s t with hst|hts
  · exact h s t hs ht hst
  · rw [abs_sub_comm,abs_sub_comm s t]
    exact h t s ht hs hts

variable [Fintype ι]

open Classical in
def cellVisits (H₀ φ Y : ℝ → ℝ) (w gap H : ℝ) (y : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => ∃ t ∈ Icc 0 H,
    |deriv (cutWeight H₀ w gap) t| * φ ((Y t-y i)/w) ≠ 0

theorem cell_visits_bound (hc : IsCutProfile H₀) (hf : IsLeafKernel φ)
    (hw : 0 < w) (hw' : w ≤ 1) (hY : LipschitzOnWith 2 Y (Icc 0 H))
    (hy : ∀ i j, i ≠ j → w ≤ |y i - y j|) (gap : ℝ) :
    ((cellVisits H₀ φ Y w gap H y).card : ℝ) ≤ 5 / √w := by
  classical
  let S := cellVisits H₀ φ Y w gap H y
  let a := ((w^4-gap)/w^5)*√w
  have he (i : ι) (hi : i ∈ S) :
      ∃ t ∈ Icc 0 H, t ∈ Ioo (a-√w) a ∧ |Y t - y i| < w := by
    obtain ⟨t,ht,hn⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨t,ht,?_,?_⟩
    · by_contra h
      rw [(cutWeight_window hc hw gap t h).1,abs_zero,zero_mul] at hn
      exact hn rfl
    · have h := abs_lt.mpr (hf.support (subset_closure (show φ ((Y t-y i)/w) ≠ 0 from
        right_ne_zero_of_mul hn)))
      rw [abs_div,abs_of_pos hw,div_lt_one hw] at h
      exact h
  have hr := sqrt_pos.mpr hw
  change (S.card : ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,Finset.card_empty,Nat.cast_zero]
    positivity
  obtain ⟨i,hi,j,hj,hij⟩ := separated_span hy S h
  obtain ⟨t,ht,ht',h₁⟩ := he i hi
  obtain ⟨s,hs,hs',h₂⟩ := he j hj
  have hv := hY.dist_le_mul t ht s hs
  simp only [Real.dist_eq,NNReal.coe_ofNat] at hv
  have hd : |t-s| ≤ √w := abs_le.mpr
    ⟨by linarith [ht'.1,hs'.2],by linarith [ht'.2,hs'.1]⟩
  have hw₁ := Real.le_sqrt_of_sq_le (show w^2 ≤ w by nlinarith)
  have hbound : (S.card : ℝ) * w ≤ 5 * √w := by
    linarith [(abs_le.mp hv).2,(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]
  apply (le_div_iff₀ hr).mpr
  apply le_of_mul_le_mul_right _ hr
  rwa [mul_assoc,Real.mul_self_sqrt hw.le]

/-- Different cells may maximize over different nonempty subsets of
the time interval. The estimate is independent of all those sets. -/
theorem cell_pair_bound (hc : IsCutProfile H₀) (hf : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ H gap : ℝ,
      ∀ {ι : Type*} [Fintype ι] (y : ι → ℝ), (∀ i j, i ≠ j → w ≤ |y i - y j|) →
      ∀ Y : ℝ → ℝ, LipschitzOnWith 2 Y (Icc 0 H) →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ m n : ℝ → ℝ,
      (∀ t ∈ Icc 0 H, 0 ≤ m t ∧ m t ≤ A) → (∀ t ∈ Icc 0 H, 0 ≤ n t ∧ n t ≤ B) →
      ∀ J : ι → Set ℝ, (∀ i, (J i).Nonempty) → (∀ i, J i ⊆ Icc 0 H) →
        (∑ i, w * sSup ((fun t => m t*n t*|deriv (cutWeight H₀ w gap) t| *
          φ ((Y t-y i)/w)) '' J i)) ≤ C * A * B := by
  classical
  obtain ⟨K,hK,hk⟩ := cutWeight_bounds hc
  have hcomp : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hf.support.trans Ioo_subset_Icc_self)
  obtain ⟨D,hD⟩ := hcomp.exists_bound_of_continuous hf.smooth.continuous
  let R := max 1 D
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨5*K*R,by positivity,?_⟩
  intro w hw hw' H gap ι inst y hy Y hY A B hA hB m n hm hn J hJ hJ'
  let S := cellVisits H₀ φ Y w gap H y
  let P := A*B*(K/√w)*R
  have hr := sqrt_pos.mpr hw
  have hb (i : ι) (t : ℝ) (ht : t ∈ J i) :
      m t*n t*|deriv (cutWeight H₀ w gap) t| * φ ((Y t-y i)/w) ≤
        if i ∈ S then P else 0 := by
    have ht' := hJ' i ht
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      have h₁ := hm t ht'
      have h₂ := hn t ht'
      have h₃ := (hk w hw gap).1 t
      have h₄ : φ ((Y t-y i)/w) ≤ R :=
        (le_abs_self _).trans ((hD _).trans (le_max_right _ _))
      unfold P
      exact mul_le_mul (mul_le_mul (mul_le_mul h₁.2 h₂.2 h₂.1 hA) h₃
        (abs_nonneg _) (by positivity)) h₄ (hf.nonneg _) (by positivity)
    · have he : |deriv (cutWeight H₀ w gap) t| * φ ((Y t-y i)/w) = 0 := by
        by_contra h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht',h⟩)
      rw [ite_eq_right hi,mul_assoc (m t*n t),he,mul_zero]
  calc
    _ ≤ ∑ i, w * (if i ∈ S then P else 0) := by
      apply Finset.sum_le_sum
      intro i _
      refine mul_le_mul_of_nonneg_left (csSup_le ((hJ i).image _) ?_) hw.le
      rintro _ ⟨t,ht,rfl⟩
      exact hb i t ht
    _ = (S.card : ℝ) * (w*P) := by
      simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    _ ≤ 5/√w * (w*P) := mul_le_mul_of_nonneg_right
      (cell_visits_bound hc hf hw hw' hY hy gap) (by unfold P; positivity)
    _ = 5*K*R*A*B := by
      unfold P
      field_simp
      rw [sq_sqrt hw.le]

end Glass
