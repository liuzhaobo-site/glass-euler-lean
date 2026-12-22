import BackFixed12
import JointParam12
import Paper.Sections.BandCost

/-! Each cell has its own maximizing time. We count just the i < j
summands, so no exceptional-label assumption is imposed on a diagonal
pair or on a pair evaluated at the other end of its bump. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
variable {H w t y : ℝ} {L N : ℕ} {a : TrialBand (Fin L) .a H} {H₀ φ : ℝ → ℝ}
  {Z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {B : Fin L → ℝ} {δ : ℝ}
  {bad : Fin L → Finset (Fin L)}

def gridFactor (hN : 0 < N) (Z : ℕ → ℝ) (P : ℝ → ℕ → ℝ) (y t : ℝ) :=
  ((theta hN Z (P t) y)^8)⁻¹

def missed (B : Fin L → ℝ) (bad : Fin L → Finset (Fin L)) (δ : ℝ)
    (a : TrialBand (Fin L) .a H) (r t : ℝ) (j l : Fin L) :=
  r * a.m j t ≤ B j ∨ j ∈ bad l ∧ a.m j t ≤ δ

def pays (hN : 0 < N) (Z : ℕ → ℝ) (P : ℝ → ℕ → ℝ)
    (H₀ φ : ℝ → ℝ) (a : TrialBand (Fin L) .a H) (w y t : ℝ)
    (B : Fin L → ℝ) (bad : Fin L → Finset (Fin L)) (δ : ℝ) :=
  ∀ j l, j < l → kernel H₀ φ w (orderedGap (fun i => a.X i 0) j l) (a.X j) y t ≠ 0 →
    missed B bad δ a (gridFactor hN Z P y t) t j l ∧ missed B bad δ a (gridFactor hN Z P y t) t l j

private theorem envelope_pos (hB : ∀ i, 0 ≤ B i) (hd : 0 ≤ δ)
    {U : Fin L → ℝ} (hU : ∀ i, 0 ≤ U i) (r : ℝ) (j l : Fin L) :
    0 ≤ envelope bad B U δ r j l := by
  have hp (i j) : 0 ≤ penalty bad U δ i j := by
    unfold penalty
    split
    · exact mul_nonneg (hU _) hd
    exact le_rfl
  exact add_nonneg (mul_nonneg (hB j) (hB l))
    (mul_nonneg (sq_nonneg r) (add_nonneg (hp j l) (hp l j)))

private theorem band_charged (hN : 0 < N) (hφ : IsLeafKernel φ)
    (hB : ∀ i, 0 ≤ B i) (hd : 0 ≤ δ) (ht : t ∈ Icc 0 H)
    (h : pays hN Z P H₀ φ a w y t B bad δ) :
    (gridFactor hN Z P y t)^2 * bandCost a H₀ φ w y t ≤
    ∑ j, ∑ l, envelope bad B (fun i => runningMass (a.m i) H) δ ((N:ℝ)^8) j l *
      kernel H₀ φ w (orderedGap (fun i => a.X i 0) j l) (a.X j) y t := by
  have hH : H ∈ Icc (0:ℝ) H := right_mem_Icc.mpr (ht.1.trans ht.2)
  have hU (i) := (a.running hH i).1
  simp only [bandCost, cellCostDensity,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  have hn : 0 ≤ kernel H₀ φ w (orderedGap (fun i => a.X i 0) j l) (a.X j) y t :=
    mul_nonneg (abs_nonneg _) (hφ.nonneg _)
  by_cases hj : j < l
  · have he : (fun s => groupWeight H₀ w (fun i => a.X i 0) s j l) =
        cutWeight H₀ w (orderedGap (fun i => a.X i 0) j l) :=
      funext fun s => ite_eq_right hj.ne
    rw [ite_eq_left hj,he,show (gridFactor hN Z P y t)^2 *
        (a.m j t * a.m l t * |deriv (cutWeight H₀ w (orderedGap (fun i => a.X i 0) j l)) t| *
          φ ((a.X j t - y)/w)) = (gridFactor hN Z P y t)^2 * a.m j t * a.m l t *
          kernel H₀ φ w (orderedGap (fun i => a.X i 0) j l) (a.X j) y t by unfold kernel; ring]
    by_cases h0 : kernel H₀ φ w (orderedGap (fun i => a.X i 0) j l) (a.X j) y t = 0
    · rw [h0,mul_zero,mul_zero]
    obtain ⟨hl,hr⟩ := h j l hj h0
    exact mul_le_mul_of_nonneg_right (pair_envelope (bad := bad) (l := j) (m := l) hB hU hd (theta_weight (Y := P t) hN Z y)
      ⟨a.pos j t ht,(a.running hH j).2 t ht⟩ ⟨a.pos l t ht,(a.running hH l).2 t ht⟩ hl hr) hn
  rw [ite_eq_right hj,mul_zero]
  exact mul_nonneg (envelope_pos (bad := bad) hB hd hU _ j l) hn

theorem charge_grid (hc : IsCutProfile H₀) (hf : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : ℝ} {L N k : ℕ} {a : TrialBand (Fin L) .a H}
      {Z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {B : Fin L → ℝ} {δ : ℝ}
      {bad : Fin L → Finset (Fin L)} (hN : 0 < N), 0 < k →
      ∀ (W W₀ : Fin (10*k) → ℝ), (∀ i, 0 ≤ B i) → 0 ≤ δ →
      (∀ i, (bad i).card ≤ N) →
      (∀ r, ∃ t ∈ Icc 0 H,
        W r = W₀ r + meshWidth 0 k * (gridFactor hN Z P (meshCenter k r) t)^2 *
          bandCost a H₀ φ (meshWidth 0 k) (meshCenter k r) t ∧
        pays hN Z P H₀ φ a (meshWidth 0 k) (meshCenter k r) t B bad δ) →
      ∑ r, W r ≤ (∑ r, W₀ r) + C*((∑ l, B l)^2 + 2*((N:ℝ)^8)^2*N*δ*a.total H) := by
  obtain ⟨C,hC,bound⟩ := sum_visits hc hf
  refine ⟨C,hC,?_⟩
  intro H L N k a Z P B δ bad hN hk W W₀ hB hd hbad h
  choose t ht he hp using h
  have hw := mesh_width_pos 0 hk
  have hw' : meshWidth 0 k ≤ 1 := by
    have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    unfold meshWidth
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  let q : Fin (10*k) := ⟨0,by omega⟩
  have hH := (ht q).1.trans (ht q).2
  have hU (l) := (a.running (right_mem_Icc.mpr hH) l).1
  have h₀ := bound _ H hw hw' (meshCenter k) t (meshCenter_separated hk) ht a.X
    (fun l => cell_lipschitz (a.lip l) (a.speed l)) (orderedGap (fun i => a.X i 0))
    (envelope bad B (fun i => runningMass (a.m i) H) δ ((N:ℝ)^8))
    (envelope_pos hB hd hU _)
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl (le_trans ?_ (h₀.trans (mul_le_mul_of_nonneg_left
    (envelope_sum B _ hU hd hbad) hC.le)))
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (band_charged hN hf hB hd (ht r) (hp r)) hw.le

end Glass.Reverse12
