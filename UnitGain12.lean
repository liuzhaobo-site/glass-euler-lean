import Integral310
import Paper.Sections.Stop
import Mathlib.Topology.MetricSpace.Thickening

/-! The pressure translation estimate is invariant under normalization,
up to the time change. This makes the constant in (3.10) uniform on
compact sets of reference states. -/
noncomputable section
open Set MeasureTheory Filter Metric Real Glass.New12
open scoped ENNReal
namespace Glass.EntropyLocal12
variable {γ a b L T J : ℝ} {U : Path} {K : Set State}

theorem time_change (ha : 0 < a) (ht : 0 < T) (f : ℝ → ℝ) :
    (∫ t, f t ∂dx (a*T)) = a*(∫ t, f (a*t) ∂dx T) := by
  unfold dx
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mul_pos ha ht).le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_mul_left f ha.ne',mul_zero,smul_eq_mul,
    mul_inv_cancel_left₀ ha.ne']

theorem unit_pressureTV (ha : 0 < a) (hb : 0 < b) (z : ℝ)
    (ht : 0 < T) (hu : Admissible γ L T U) (hp : PressureTV γ L T U J) :
    PressureTV γ L (unitTime a b*T) (unitPath a b z U) (unitTime a b*J) := by
  have hd : 0 < unitTime a b := sqrt_pos.mpr (div_pos ha hb)
  obtain ⟨K,_,hK,hval⟩ := hu.2.1
  intro h hh hl
  rw [time_change hd ht, mul_left_comm h]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hp h hh hl)) hd.le
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
  have hv := hval t (Ioo_subset_Icc_self hmem)
  have hs : Ioo 0 (L-h) ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl (sub_le_self _ hh.le)
  have hm : MapsTo (fun x => x+h) (Ioo 0 (L-h)) (Ioo 0 L) :=
    fun _ hx => ⟨add_pos hx.1 hh,lt_sub_iff_add_lt.mp hx.2⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hv,
    ((measurePreserving_add_right volume h).quasiMeasurePreserving.restrict hm).ae hv] with x hx hy
  simp only [unitPath,mul_div_cancel_left₀ _ hd.ne',unit_pressure ha hb,
    log_mul hb.ne' (hK hy).2.ne',log_mul hb.ne' (hK hx).2.ne',add_sub_add_left_eq_sub]

theorem uniform_local_gain (hg : 1 < γ) (hc : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ p ∈ K, LocalGain γ p r C := by
  have href : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,C,hr,hC,gain⟩ := local_gain hg href
  obtain ⟨D,hD,norm⟩ := normalize_uniform hg hc (fun _ h => hk h)
  refine ⟨r/D,C*D^3,by positivity,by positivity,?_⟩
  intro p hp L T ρ J hL hT hρ hρr hJ U hu hb htv
  let a := γ/p 0
  let b := (pressure γ p)⁻¹
  let z := unitShift γ p
  have ha : 0 < a := div_pos (one_pos.trans hg) (hk hp).1
  have hb' : 0 < b := inv_pos.mpr (hk hp).2
  have hd : 0 < unitTime a b := sqrt_pos.mpr (div_pos ha hb')
  have hf (x y) : dist (unitMap a b z x) (unitMap a b z y) ≤ D * dist x y :=
    ((norm p hp).2.2 x y).1
  have hbu := unit_budget ha hb' hD hf hρ hb
  rw [show unitMap a b z p = reference γ from normalized_eq hg (hk hp)] at hbu
  have hρ' : D*ρ ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hD).mp hρr
  have hg' := gain L _ _ _ hL (mul_pos hd hT) (mul_pos hD hρ) hρ' (mul_nonneg hd.le hJ) _
    (unit_admissible hg ha hb' z hu) hbu (unit_pressureTV ha hb' z hT hu htv)
  refine le_trans (le_of_eq ?_) (hg'.trans ?_)
  · obtain ⟨S,_,hS,hv⟩ := hu.2.1
    apply integral_congr_ae
    filter_upwards [hv 0 (left_mem_Icc.mpr hT.le),hv T (right_mem_Icc.mpr hT.le)] with x hx hy
    simp only [unitPath,mul_div_cancel_left₀ _ hd.ne',zero_div,unit_entropy ha hb' (hS hx),
      unit_entropy ha hb' (hS hy),add_sub_add_right_eq_sub]
  have htime : unitTime a b ≤ D := (norm p hp).2.1
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htime hJ)
    (by positivity : 0 ≤ C*(D*ρ)^2)).trans_eq (by ring)

end Glass.EntropyLocal12
