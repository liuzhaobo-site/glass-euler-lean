import Paper.Sections.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Pointwise convergence of profiles of uniformly bounded variation implies
L¹ convergence along an arbitrary filter. The sample points are in the open
interval, so no endpoint representatives need to be prescribed. -/

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Glass

/-- An equally spaced mesh of width h controls the L¹ distance by the
midpoint sum and h times the sum of the two variation bounds. -/
theorem bv_grid_bound {L h : ℝ} {n : ℕ} (hL : 0 < L) (hh : 0 < h)
    (hn : (n : ℝ)*h = L) :
    ∃ y : ℕ → ℝ, (∀ j < n, y j ∈ Ioo 0 L) ∧
      ∀ (f g : Profile) (M : ℝ), eVariationOn f (Ioo 0 L) ≤ ENNReal.ofReal M →
        eVariationOn g (Ioo 0 L) ≤ ENNReal.ofReal M →
        l1 L f g ≤ h * ((ENNReal.ofReal M).toReal + (ENNReal.ofReal M).toReal +
          ∑ j ∈ Finset.range n, ‖f (y j) - g (y j)‖) := by
  let a (j : ℕ) := (j : ℝ)*h
  let y (j : ℕ) := a j + h/2
  let K (j : ℕ) := Ioo 0 L ∩ Icc (a j) (a (j+1))
  have hm : StrictMono a := fun _ _ hlt =>
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hh
  have ha : a 0 = 0 := by simp [a]
  have hb : a n = L := hn
  have he (j : ℕ) : a (j+1) - a j = h := by simp [a, add_mul]
  have hr (j : ℕ) (hj : j < n) : Ioo (a j) (a (j+1)) ⊆ Ioo 0 L :=
    Ioo_subset_Ioo (ha ▸ hm.monotone (Nat.zero_le j)) (hb ▸ hm.monotone hj)
  have hy (j : ℕ) : y j ∈ Ioo (a j) (a (j+1)) := by
    unfold y
    constructor <;> linarith [he j]
  have hi (j : ℕ) (hj : j < n) : y j ∈ K j :=
    ⟨hr j hj (hy j), Ioo_subset_Icc_self (hy j)⟩
  refine ⟨y, fun j hj => (hi j hj).1, ?_⟩
  intro f g M hf hg
  have hf' : BoundedVariationOn f (Ioo 0 L) := (hf.trans_lt ENNReal.ofReal_lt_top).ne
  have hg' : BoundedVariationOn g (Ioo 0 L) := (hg.trans_lt ENNReal.ofReal_lt_top).ne
  let v (u : Profile) (j : ℕ) := (eVariationOn u (K j)).toReal
  have hsum (u : Profile) (hu : eVariationOn u (Ioo 0 L) ≤ ENNReal.ofReal M) :
      ∑ j ∈ Finset.range n, v u j ≤ (ENNReal.ofReal M).toReal := by
    have hfin : BoundedVariationOn u (Ioo 0 L) := (hu.trans_lt ENNReal.ofReal_lt_top).ne
    have hmid (j : ℕ) (hj : 0 < j) (hjn : j < n) : a j ∈ Ioo 0 L :=
      ⟨ha ▸ hm hj, hb ▸ hm hjn⟩
    have hcut (j : ℕ) (_ : j ∈ Finset.range n) : eVariationOn u (K j) ≠ ∞ :=
      hfin.mono inter_subset_left
    unfold v
    rw [← ENNReal.toReal_sum hcut]
    unfold K
    rw [eVariationOn.sum u hm.monotone hmid]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eVariationOn.mono _ inter_subset_left).trans hu)
  let G := fun x => ‖f x - g x‖
  have hG : IntegrableOn G (Ioo 0 L) :=
    ((bv_slice_integrable hf').sub (bv_slice_integrable hg')).norm
  have hcell (j : ℕ) (hj : j < n) : IntervalIntegrable G volume (a j) (a (j+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hm (Nat.lt_succ_self j)).le).mpr
      (hG.mono_set (hr j hj))
  have hest (j : ℕ) (hj : j < n) :
      (∫ x in a j..a (j+1), G x) ≤ h * (v f j + v g j + G (y j)) := by
    have hbound (x : ℝ) (hx : x ∈ Ioo (a j) (a (j+1))) :
        G x ≤ v f j + v g j + G (y j) := by
      have hmem : x ∈ K j := ⟨hr j hj hx, Ioo_subset_Icc_self hx⟩
      have h₁ : dist (f x) (f (y j)) ≤ v f j :=
        (hf'.mono (show K j ⊆ Ioo 0 L from inter_subset_left)).dist_le hmem (hi j hj)
      have h₂ : dist (g (y j)) (g x) ≤ v g j :=
        (hg'.mono (show K j ⊆ Ioo 0 L from inter_subset_left)).dist_le (hi j hj) hmem
      unfold G
      rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
      linarith only [h₁, h₂, dist_triangle (f x) (f (y j)) (g x),
        dist_triangle (f (y j)) (g (y j)) (g x)]
    have hu := intervalIntegral.integral_mono_on_of_le_Ioo (hm (Nat.lt_succ_self j)).le
      (hcell j hj) (intervalIntegrable_const (c := v f j + v g j + G (y j))) hbound
    rwa [intervalIntegral.integral_const, he j, smul_eq_mul] at hu
  have ht := intervalIntegral.sum_integral_adjacent_intervals hcell
  rw [ha, hb, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] at ht
  change (∫ x in Ioo 0 L, G x) ≤ _
  rw [← ht]
  refine (Finset.sum_le_sum (fun j hj => hest j (Finset.mem_range.mp hj))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hsum f hf) (hsum g hg)) le_rfl) hh.le

theorem bv_tendsto_l1 {ι : Type} {l : Filter ι} [l.NeBot] {L M : ℝ}
    (hL : 0 < L) {F : ι → Profile} {f : Profile}
    (hF : ∀ i, eVariationOn (F i) (Ioo 0 L) ≤ ENNReal.ofReal M)
    (hf : eVariationOn f (Ioo 0 L) ≤ ENNReal.ofReal M)
    (ht : ∀ x ∈ Ioo 0 L, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => l1 L (F i) f) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := (ENNReal.ofReal M).toReal
  have hc : 0 ≤ C := ENNReal.toReal_nonneg
  obtain ⟨n,hn⟩ := exists_nat_gt (L*(C+C)/ε)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  let h := L / n
  have hh : 0 < h := div_pos hL hn'
  have he : (n : ℝ)*h = L := mul_div_cancel₀ _ hn'.ne'
  have hsmall : h*(C+C) < ε := by
    unfold h
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn']
    rw [mul_comm ε]
    exact (div_lt_iff₀ hε).mp hn
  obtain ⟨y,hy,grid⟩ := bv_grid_bound hL hh he
  have hlim : Tendsto (fun i => ∑ j ∈ Finset.range n, ‖F i (y j) - f (y j)‖)
      l (𝓝 0) := by
    have h' : Tendsto (fun i => ∑ j ∈ Finset.range n, ‖F i (y j) - f (y j)‖)
        l (𝓝 (∑ j ∈ Finset.range n, ‖f (y j) - f (y j)‖)) := by
      apply tendsto_finsetSum
      intro j hj
      exact ((ht _ (hy j (Finset.mem_range.mp hj))).sub_const _).norm
    simpa using h'
  have hlim' := (hlim.const_add (C+C)).const_mul h
  rw [add_zero] at hlim'
  filter_upwards [hlim'.eventually (gt_mem_nhds hsmall)] with i hi
  have hnn : 0 ≤ l1 L (F i) f := integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact (grid (F i) f M (hF i) hf).trans_lt hi

end Glass
