import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Backwards marker placement, §5.2. The main trajectory has a separate
index, so that a family of n trailing markers is indexed by Fin n. -/
open Set MeasureTheory
open scoped NNReal
namespace Glass

/-- The velocity need not be continuous in time. -/
def MarkerFlow (T : ℝ) (F : ℝ → ℝ → ℝ) (X : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
    IntervalIntegrable (fun r => F r (X r)) volume s t ∧
    X t - X s = ∫ r in s..t, F r (X r)

variable {T : ℝ} {X Y : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

theorem MarkerFlow.continuous (h : MarkerFlow T F X) (ht : 0 ≤ T) :
    ContinuousOn X (Icc 0 T) := by
  have h0 := left_mem_Icc.mpr ht
  have hi := (h 0 h0 T (right_mem_Icc.mpr ht) ht).1
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  refine (hc.add (continuousOn_const (c := X 0))).congr ?_
  intro t h'
  exact (sub_eq_iff_eq_add.mp (h 0 h0 t h' h'.1).2)

/-- Two integral solutions of the same spatially Lipschitz field agree from
any point of coincidence onwards. Apply Gronwall to the integral of the distance. -/
theorem marker_unique {K : ℝ≥0} (hF : ∀ t ∈ Icc 0 T, LipschitzWith K (F t))
    (hx : MarkerFlow T F X) (hy : MarkerFlow T F Y)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (he : X s = Y s) : X t = Y t := by
  let D := fun r => |X r - Y r|
  let B := fun u => ∫ r in s..u, D r
  have hi : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  have hT := hs.1.trans hs.2
  have hc : ContinuousOn D (Icc s t) :=
    (((hx.continuous hT).sub (hy.continuous hT)).abs).mono hi
  have hI (u : ℝ) (hu : u ∈ Icc s t) : IntervalIntegrable D volume s u :=
    (hc.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
  have hB : ContinuousOn B (Icc s t) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hI t (right_mem_Icc.mpr hst)) left_mem_uIcc
    rwa [uIcc_of_le hst] at h
  have hB' (u : ℝ) (hu : u ∈ Ico s t) : HasDerivWithinAt B (D u) (Ici u) u := by
    have hmem : Icc s t ∈ nhdsWithin u (Ioi u) :=
      nhdsWithin_mono u Ioi_subset_Ici_self (Icc_mem_nhdsGE_of_mem hu)
    exact intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi u)
      (hI u (Ico_subset_Icc_self hu))
      ⟨Icc s t,hmem,hc.aestronglyMeasurable measurableSet_Icc⟩
      ((hc u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin hmem)
  have hd (u : ℝ) (hu : u ∈ Icc s t) : D u ≤ K * B u := by
    obtain ⟨hix,hex⟩ := hx s hs u (hi hu) hu.1
    obtain ⟨hiy,hey⟩ := hy s hs u (hi hu) hu.1
    have heq : X u - Y u = ∫ r in s..u, F r (X r) - F r (Y r) := by
      rw [intervalIntegral.integral_sub hix hiy,← hex,← hey,he,sub_sub_sub_cancel_right]
    change |X u - Y u| ≤ (K:ℝ) * ∫ r in s..u, D r
    rw [heq,← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs hu.1).trans
    refine intervalIntegral.integral_mono_on hu.1 (hix.sub hiy).abs
      ((hI u hu).const_mul K) ?_
    intro r hr
    have hh := (hF r (hi (Icc_subset_Icc le_rfl hu.2 hr))).dist_le_mul (X r) (Y r)
    simpa only [Real.dist_eq,D] using hh
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := (K:ℝ))
    hB hB' (by simp [B]) (by
      intro u hu
      have hnn : 0 ≤ D u := abs_nonneg _
      rw [Real.norm_of_nonneg hnn]
      exact (hd u (Ico_subset_Icc_self hu)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) K.coe_nonneg))
  have h := hd t (right_mem_Icc.mpr hst)
  rw [hzero t (right_mem_Icc.mpr hst),mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem marker_backwards {K : ℝ≥0} (hF : ∀ t ∈ Icc 0 T, LipschitzWith K (F t))
    (hx : MarkerFlow T F X) (hy : MarkerFlow T F Y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (h : X t < Y t) : X 0 < Y 0 := by
  by_contra! h0
  have hT := ht.1.trans ht.2
  have hc := ((hy.continuous hT).sub (hx.continuous hT)).mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.1 hc
    (show (0:ℝ) ∈ Icc (Y 0-X 0) (Y t-X t) from ⟨sub_nonpos.mpr h0,(sub_pos.mpr h).le⟩)
  exact h.ne (marker_unique hF hx hy ⟨hs.1,hs.2.trans ht.2⟩ ht hs.2 (sub_eq_zero.mp he).symm)

variable {A : Type*} [TopologicalSpace A] {n : ℕ} {m M : ℝ}
  {Y₀ : A → ℝ → ℝ} {Z : A → Fin n → ℝ → ℝ} {t : A → Fin n → ℝ}

/-- A meeting with the main curve fixes the positive offset. At an earlier
meeting the later trailer lies strictly farther to the left. -/
theorem marker_update (hZ : Continuous Z) (hm : 0 < m) (hM : 0 < M) (hT : M*T < 1/2)
    (ht : ∀ a i, t a i ∈ Ioc 0 T) (ho : ∀ a, StrictMono (t a))
    (h0 : ∀ a, Y₀ a 0 = 0) (he : ∀ a i, Z a i (t a i) = Y₀ a (t a i))
    (hs : ∀ a i, ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      m*(v-u) ≤ (Z a i v - Y₀ a v) - (Z a i u - Y₀ a u) ∧
      (Z a i v - Y₀ a v) - (Z a i u - Y₀ a u) ≤ M*(v-u))
    (hb : ∀ a i j, ∀ u ∈ Icc 0 T, Z a i u < Z a j u → Z a i 0 < Z a j 0) :
    Continuous (fun a i => -Z a i 0) ∧ ∀ a, StrictMono (fun i => -Z a i 0) ∧
      ∀ i, -Z a i 0 ∈ Ioo (0:ℝ) (1/2) ∧ m*t a i ≤ -Z a i 0 ∧ -Z a i 0 ≤ M*t a i := by
  refine ⟨continuous_pi (fun i => ((continuous_apply 0).comp ((continuous_apply i).comp hZ)).neg),?_⟩
  intro a
  have hu (i : Fin n) := Ioc_subset_Icc_self (ht a i)
  constructor
  · intro i j hij
    have hlt := ho a hij
    have hd := (hs a j _ (hu i) _ (hu j) hlt.le).1
    rw [he a j,sub_self,zero_sub] at hd
    apply neg_lt_neg
    apply hb a j i _ (hu i)
    rw [he a i]
    exact sub_neg.mp (neg_pos.mp ((mul_pos hm (sub_pos.mpr hlt)).trans_le hd))
  · intro i
    have hi := ht a i
    have h := hs a i 0 (left_mem_Icc.mpr (hi.1.le.trans hi.2)) _ (hu i) hi.1.le
    rw [he a i,h0 a,sub_self,zero_sub,sub_zero,sub_zero] at h
    exact ⟨⟨(mul_pos hm hi.1).trans_le h.1,
      (h.2.trans (mul_le_mul_of_nonneg_left hi.2 hM.le)).trans_lt hT⟩,h⟩

theorem marker_update_integral (hZ : Continuous Z) (hm : 0 < m) (hM : 0 < M) (hT : M*T < 1/2)
    (ht : ∀ a i, t a i ∈ Ioc 0 T) (ho : ∀ a, StrictMono (t a))
    (h0 : ∀ a, Y₀ a 0 = 0) (he : ∀ a i, Z a i (t a i) = Y₀ a (t a i))
    (hs : ∀ a i, ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      m*(v-u) ≤ (Z a i v - Y₀ a v) - (Z a i u - Y₀ a u) ∧
      (Z a i v - Y₀ a v) - (Z a i u - Y₀ a u) ≤ M*(v-u))
    {V : A → ℝ → ℝ → ℝ} {K : A → ℝ≥0}
    (hV : ∀ a r, r ∈ Icc 0 T → LipschitzWith (K a) (V a r))
    (hf : ∀ a i, MarkerFlow T (V a) (Z a i)) :
    Continuous (fun a i => -Z a i 0) ∧ ∀ a, StrictMono (fun i => -Z a i 0) ∧
      ∀ i, -Z a i 0 ∈ Ioo (0:ℝ) (1/2) ∧ m*t a i ≤ -Z a i 0 ∧ -Z a i 0 ≤ M*t a i :=
  marker_update hZ hm hM hT ht ho h0 he hs
    (fun a i j _ hu => marker_backwards (hV a) (hf a i) (hf a j) hu)

/-- The two clipped fields in (5.2) give the required separation. -/
theorem marker_update_clipped {c : A → ℝ → ℝ → ℝ} {K : A → ℝ≥0} {p q l u : ℝ}
    (hZ : Continuous Z) (hpq : p < q) (hT : (max q u - min p l)*T < 1/2)
    (ht : ∀ a i, t a i ∈ Ioc 0 T) (ho : ∀ a, StrictMono (t a))
    (h0 : ∀ a, Y₀ a 0 = 0) (he : ∀ a i, Z a i (t a i) = Y₀ a (t a i))
    (hc : ∀ a r, r ∈ Icc 0 T → LipschitzWith (K a) (c a r))
    (hr : ∀ a r, r ∈ Icc 0 T → ∀ x, c a r x ∈ Icc l u)
    (hmain : ∀ a, MarkerFlow T (fun r x => min p (c a r x)) (Y₀ a))
    (htrail : ∀ a i, MarkerFlow T (fun r x => max q (c a r x)) (Z a i)) :
    Continuous (fun a i => -Z a i 0) ∧ ∀ a, StrictMono (fun i => -Z a i 0) ∧
      ∀ i, -Z a i 0 ∈ Ioo (0:ℝ) (1/2) ∧
        (q-p)*t a i ≤ -Z a i 0 ∧ -Z a i 0 ≤ (max q u - min p l)*t a i := by
  have hM := sub_pos.mpr (((min_le_left p l).trans_lt hpq).trans_le (le_max_left q u))
  refine marker_update_integral hZ (sub_pos.mpr hpq) hM hT ht ho h0 he ?_
    (fun a r h => (hc a r h).const_max q) htrail
  intro a i s hs v hv hsv
  obtain ⟨hX,hx⟩ := hmain a s hs v hv hsv
  obtain ⟨hY,hy⟩ := htrail a i s hs v hv hsv
  rw [sub_sub_sub_comm,hy,hx,← intervalIntegral.integral_sub hY hX]
  have hmem := Icc_subset_Icc hs.1 hv.2
  constructor
  · have h := intervalIntegral.integral_mono_on hsv
      (intervalIntegrable_const (c := q-p)) (hY.sub hX) (fun _ _ =>
        sub_le_sub (le_max_left _ _) (min_le_left _ _))
    rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at h
  · have h := intervalIntegral.integral_mono_on hsv (hY.sub hX)
      (intervalIntegrable_const (c := max q u - min p l)) (fun r h =>
        sub_le_sub (max_le_max le_rfl (hr a r (hmem h) _).2)
          (min_le_min le_rfl (hr a r (hmem h) _).1))
    rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at h

end Glass
