import GridBudget12
import Tail12
import Next.RefinedWeights

/-! The total base allocation is at most one. On a fine enough refinement
this bounds each base cell by the square root of the fine width. A bound
by the width itself need not be available uniformly in the coarse count. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology NNReal
namespace Glass.Reverse12.Weighted.RateMap
open Rank
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {X κ : Type} [TopologicalSpace X] [Fintype κ]
  {H B b c : ℝ} {R : ℝ≥0} {L n k m : ℕ}
  {H₀ φ : ℝ → ℝ} {Z : ℕ → ℝ} {i : ℕ → κ}
  {p : X → ↥(box L κ (Tags ((n+1)*k)) H B R)}
  {u : X → Fin (n+1) → ℝ × ℝ} {v : X} {a : TrialBand (Fin L) .a H}

omit [TopologicalSpace X] in
theorem meshInput_small (hk : n+1 ≤ k) (hc : 0 < c) (hb : 0 < b)
    (hbase : (∑ r, meshInput k u c b v r) ≤ 1) (r : Tags ((n+1)*k)) :
    meshInput k u c b v r ≤ √(meshWidth 0 ((n+1)*k)) := by
  have hk₀ : 0 < k := by omega
  have hk' : (n:ℝ)+1 ≤ k := by exact_mod_cast hk
  rw [meshInput_total _ _ _ hk₀] at hbase
  rw [mesh_refine]
  change meshWeight k c b (meanJumps (u v)) r.val ≤ _
  by_cases h : ∃ j : Fin n, r.val ∈ gapCells k j
  · obtain ⟨j,hj⟩ := h
    rw [mesh_inside _ _ _ hj]
    have hz := div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun j => ‖meanJumps (u v) j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (by positivity : 0 ≤ c*b)
    refine (div_le_div_of_nonneg_right (hz.trans hbase) (by positivity : 0 ≤ 4*(k:ℝ))).trans
      (le_sqrt_of_sq_le ?_)
    unfold meshWidth
    field_simp
    linarith
  rw [mesh_outside _ _ _ (not_exists.mp h)]
  exact sqrt_nonneg _

private theorem pair_majorant {t y w r : ℝ} (hφ : IsLeafKernel φ) (ht : t ∈ Icc 0 H) :
    r^2 * bandCost a H₀ φ w y t ≤
    ∑ j, ∑ l, r^2*a.m j t*a.m l t *
      kernel H₀ φ w (orderedGap (fun i => a.X i 0) j l) (a.X j) y t := by
  simp only [bandCost,cellCostDensity,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  by_cases hj : j < l
  · have he : (fun s => groupWeight H₀ w (fun i => a.X i 0) s j l) =
        cutWeight H₀ w (orderedGap (fun i => a.X i 0) j l) :=
      funext fun s => ite_eq_right hj.ne
    rw [ite_eq_left hj,he,kernel]
    exact le_of_eq (by ring)
  rw [ite_eq_right hj,mul_zero,kernel]
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (a.pos j t ht)) (a.pos l t ht))
    (mul_nonneg (abs_nonneg _) (hφ.nonneg _))

theorem box_cell (hcut : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X κ : Type} [TopologicalSpace X] [Fintype κ]
      {H B b c : ℝ} {R : ℝ≥0} {L n k m : ℕ} {Z : ℕ → ℝ}
      {p : X → ↥(box L κ (Tags ((n+1)*k)) H B R)}
      {u : X → Fin (n+1) → ℝ × ℝ} {a : TrialBand (Fin L) .a H},
      ∀ (hh : 0 ≤ H) (hm : 0 < m), n+1 ≤ k → 0 < c → 0 < b →
      Continuous p → Continuous u → ∀ (v : X) (e : Fin L ≃ Fin L) (i : ℕ → κ),
      (∀ t ∈ Icc 0 H, ∀ j, boxMass hh p v t (e j) = a.m j t) →
      (∀ t ∈ Icc 0 H, ∀ j, boxLeft hh p v t (e j) = a.X j t) →
      SharedSpeed a H₀ (meshWidth 0 ((n+1)*k)) → a.total H ≤ 2 →
      (∑ r, meshInput k u c b v r) ≤ 1 →
      ∀ r, boxWeights hh hm Z H₀ φ i p u c b v r ≤
        cellFactor m 1 C * √(meshWidth 0 ((n+1)*k)) := by
  obtain ⟨C,hC,hker⟩ := kernel_bound hcut hφ
  refine ⟨C+1,by positivity,?_⟩
  intro X κ _ _ H B b c R L n k m Z p u a hh hm hk hc hb hp hu v e i hmass hx hshare htot hbase r
  have hk₀ : 0 < k := by omega
  have hN : 0 < (n+1)*k := by positivity
  have hw := mesh_width_pos 0 hN
  have hw' : meshWidth 0 ((n+1)*k) ≤ 1 := by
    have h₁ : 1 ≤ (((n+1)*k:ℕ):ℝ) := by exact_mod_cast hN
    unfold meshWidth
    rw [div_le_iff₀ (by positivity),Nat.cast_zero]
    linarith
  obtain ⟨_,_,_,hmax⟩ := boxWeights_spec hh hm Z hk₀ hc hb hcut hφ i hp hu
  obtain ⟨t,ht,he,_⟩ := hmax v r
  rw [box_density (φ := φ) Z i _ hh hm hk₀ hcut ht hmass hx hshare] at he
  rw [he]
  have ht' : ∑ j, a.m j t ≤ 2*1 :=
    (Finset.sum_le_sum fun j _ => (a.running (right_mem_Icc.mpr hh) j).2 t ht).trans
      (htot.trans (by norm_num))
  have hfactor : 1 + cellFactor m 1 C ≤ cellFactor m 1 (C+1) := by
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    unfold cellFactor
    linarith only [one_le_pow₀ (one_le_pow₀ h₁ (n := 8)) (n := 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfactor (sqrt_nonneg _))
  rw [add_mul 1 (cellFactor m 1 C),one_mul]
  refine add_le_add (meshInput_small hk hc hb hbase r) ?_
  refine cell_weight (y := meshCenter ((n+1)*k) r) (t := t) (hker _ hw) hC.le hw hw' (orderedGap (fun i => a.X i 0))
    a.X (fun j => a.m j t) (fun j => a.pos j t ht) ht' hw.le
    (theta_weight (Y := boxPrincipal hh i p v t) hm Z (meshCenter ((n+1)*k) r)) ?_
  rw [zero_add]
  exact mul_le_mul_of_nonneg_left (pair_majorant hφ ht) hw.le

end Glass.Reverse12.Weighted.RateMap
