import Paper.Sections.Match
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Real.Sqrt

/-! §6.1, pp. 7–8. There are N = n + 1 coarse cells, as in Match.
Both fine cells and the n gaps are numbered from zero. -/
noncomputable section
open Finset
namespace Glass

variable {n k : ℕ} {c b : ℝ} {E : Type*} [NormedAddCommGroup E]

def meshWidth (n k : ℕ) : ℝ := 1 / (8 * ((n:ℝ)+1) * k)

def meshEdge (n k r : ℕ) : ℝ := -1/8 + r * meshWidth n k

def gapStart (k : ℕ) (i : Fin n) : ℕ := (n+1 + 8*i.val + 6)*k

def gapCells (k : ℕ) (i : Fin n) : Finset ℕ :=
  Ico (gapStart k i) (gapStart k i + 4*k)

theorem mesh_width_pos (n : ℕ) (hk : 0 < k) : 0 < meshWidth n k := by
  unfold meshWidth
  positivity

theorem mesh_geometry (n : ℕ) (hk : 0 < k) :
    1 / meshWidth n k = 8 * ((n:ℝ)+1) * k ∧
    meshEdge n k 0 = -1/8 ∧ meshEdge n k (10*(n+1)*k) = 9/8 ∧
    ∀ r, meshEdge n k (r+1) - meshEdge n k r = meshWidth n k := by
  refine ⟨by simp [meshWidth],by simp [meshEdge],?_,?_⟩
  · unfold meshEdge meshWidth
    push_cast
    field_simp
    ring
  · intro r
    unfold meshEdge
    push_cast
    ring

/-- The two edges are the end of the first middle half and the beginning
of the next. The gap has length 1/(2N). -/
theorem gap_geometry (hk : 0 < k) (i : Fin n) :
    meshEdge n k (gapStart k i) = ((i.val:ℝ) + 3/4) / (n+1:ℝ) ∧
    meshEdge n k (gapStart k i + 4*k) = ((i.val:ℝ) + 5/4) / (n+1:ℝ) := by
  unfold meshEdge gapStart meshWidth
  push_cast
  constructor <;> field_simp <;> ring

theorem gap_count (k : ℕ) (i : Fin n) : (gapCells k i).card = 4*k := by
  simp [gapCells]

theorem gap_inside (k : ℕ) (i : Fin n) : gapCells k i ⊆ range (10*(n+1)*k) := by
  have h : gapStart k i + 4*k ≤ 10*(n+1)*k := by
    rw [gapStart, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  intro r hr
  exact mem_range.mpr ((mem_Ico.mp hr).2.trans_le h)

private theorem gap_order {i j : Fin n} (h : i < j) :
    gapStart k i + 4*k ≤ gapStart k j := by
  rw [gapStart, gapStart, ← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem gap_unique {i j : Fin n} {r : ℕ} (hi : r ∈ gapCells k i) (hj : r ∈ gapCells k j) :
    i = j := by
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact (not_lt.mpr ((gap_order h).trans hj₁) hi₂).elim
  · exact h
  · exact (not_lt.mpr ((gap_order h).trans hi₁) hj₂).elim

def meshWeight (k : ℕ) (c b : ℝ) (D : Fin n → E) (r : ℕ) : ℝ :=
  ∑ i, if r ∈ gapCells k i then ‖D i‖ / (c*b) / (4*k) else 0

def meshWeights (k : ℕ) (c b : ℝ) (D : Fin n → E) : Fin (10*(n+1)*k) → ℝ :=
  fun r => meshWeight k c b D r.val

theorem mesh_inside (c b : ℝ) (D : Fin n → E) {i : Fin n} {r : ℕ} (hr : r ∈ gapCells k i) :
    meshWeight k c b D r = ‖D i‖ / (c*b) / (4*k) := by
  unfold meshWeight
  rw [sum_eq_single i, ite_eq_left hr]
  · intro j _ hj
    exact ite_eq_right (fun h => hj (gap_unique h hr))
  · simp

theorem mesh_outside (c b : ℝ) (D : Fin n → E) {r : ℕ} (hr : ∀ i : Fin n, r ∉ gapCells k i) :
    meshWeight k c b D r = 0 :=
  sum_eq_zero (fun i _ => ite_eq_right (hr i))

theorem mesh_density (hk : 0 < k) (c b : ℝ) (D : Fin n → E) {i : Fin n} {r : ℕ}
    (hr : r ∈ gapCells k i) :
    meshWeight k c b D r / meshWidth n k = 2*(n+1:ℝ)*(‖D i‖/(c*b)) := by
  rw [mesh_inside c b D hr, meshWidth, one_div, div_inv_eq_mul]
  generalize ‖D i‖ / (c*b) = w
  field_simp
  ring

theorem mesh_gap_sum (hk : 0 < k) (c b : ℝ) (D : Fin n → E) (i : Fin n) :
    ∑ r ∈ gapCells k i, meshWeight k c b D r = ‖D i‖ / (c*b) := by
  calc
    _ = ∑ _r ∈ gapCells k i, ‖D i‖ / (c*b) / (4*k) :=
      sum_congr rfl (fun _ hr => mesh_inside c b D hr)
    _ = _ := by
      rw [sum_const, gap_count, nsmul_eq_mul]
      push_cast
      exact mul_div_cancel₀ _ (by positivity)

theorem mesh_sum (hk : 0 < k) (c b : ℝ) (D : Fin n → E) :
    ∑ r, meshWeights k c b D r = (∑ i, ‖D i‖) / (c*b) := by
  unfold meshWeights
  rw [Fin.sum_univ_eq_sum_range]
  unfold meshWeight
  rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_filter, show (range (10*(n+1)*k)).filter (fun r => r ∈ gapCells k i) =
      gapCells k i by
        ext r
        exact mem_filter.trans (and_iff_right_of_imp (fun h => gap_inside k i h)),
    sum_const, gap_count, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

theorem mesh_continuous (n k : ℕ) (c b : ℝ) :
    Continuous (meshWeights (n := n) (E := E) k c b) := by
  apply continuous_pi
  intro r
  unfold meshWeights meshWeight
  apply continuous_finsetSum
  intro i _
  by_cases h : r.val ∈ gapCells k i
  · simp only [ite_eq_left h]
    exact ((continuous_apply i).norm.div_const _).div_const _
  · simp only [ite_eq_right h]
    exact continuous_const

def meanJumps (u : Fin (n+1) → E) (i : Fin n) := u i.succ - u i.castSucc

theorem mesh_means_continuous (n k : ℕ) (c b : ℝ) :
    Continuous (fun u : Fin (n+1) → E => meshWeights k c b (meanJumps u)) := by
  exact (mesh_continuous n k c b).comp
    (continuous_pi (fun i => (continuous_apply i.succ).sub (continuous_apply i.castSucc)))

def meshCell (n k r : ℕ) := Set.Icc (meshEdge n k r) (meshEdge n k (r+1))

theorem mesh_cover {m j : ℕ} (hj : 0 < j) {x : ℝ}
    (hx : x ∈ Set.Icc (meshEdge n k m) (meshEdge n k (m+j))) :
    ∃ r ∈ Ico m (m+j), x ∈ meshCell n k r := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases ht : meshEdge n k (m+j) ≤ x
    · exact ⟨m+j, mem_Ico.mpr ⟨by omega,by omega⟩,ht,hx.2⟩
    have hj' : 0 < j := by
      by_contra! h
      have he : j = 0 := by omega
      subst j
      exact ht hx.1
    obtain ⟨r,hr,hr'⟩ := ih hj' ⟨hx.1,(lt_of_not_ge ht).le⟩
    exact ⟨r,mem_Ico.mpr ⟨(mem_Ico.mp hr).1, (mem_Ico.mp hr).2.trans (by omega)⟩,hr'⟩

theorem gap_cover (hk : 0 < k) (i : Fin n) {x : ℝ}
    (hx : x ∈ Set.Icc (((i.val:ℝ)+3/4)/(n+1:ℝ)) (((i.val:ℝ)+5/4)/(n+1:ℝ))) :
    ∃ r : Fin (10*(n+1)*k), r.val ∈ gapCells k i ∧ x ∈ meshCell n k r.val ∧
      meshCell n k r.val ⊆ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := gap_geometry hk i
  rw [← hl, ← hr] at hx
  obtain ⟨r,hg,hx'⟩ := mesh_cover (by positivity) hx
  refine ⟨⟨r,mem_range.mp (gap_inside k i hg)⟩,hg,hx',?_⟩
  have hmono : Monotone (meshEdge n k) := by
    intro a b hab
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab)
      (mesh_width_pos _ hk).le) _
  have hl' : 0 < meshEdge n k (gapStart k i) := by rw [hl]; positivity
  have hr' : meshEdge n k (gapStart k i + 4*k) < 1 := by
    rw [hr, div_lt_iff₀ (by positivity)]
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    linarith
  intro y hy
  exact ⟨hl'.trans_le ((hmono (mem_Ico.mp hg).1).trans hy.1),
    (hy.2.trans (hmono (Nat.succ_le_of_lt (mem_Ico.mp hg).2))).trans_lt hr'⟩

/-- The numerical implication used on Γ in §6.2. Here v is the norm of
the incoming derivative, and s the derivative of the shifted entropy. -/
theorem mesh_slope (hk : 0 < k) (hc : 0 < c) (hb : 0 < b)
    {D : Fin n → E} (i : Fin n) {x s v : ℝ}
    (hx : x ∈ Set.Icc (((i.val:ℝ)+3/4)/(n+1:ℝ)) (((i.val:ℝ)+5/4)/(n+1:ℝ)))
    (hs : ∀ r : Fin (10*(n+1)*k), x ∈ meshCell n k r.val →
      meshCell n k r.val ⊆ Set.Ioo (0:ℝ) 1 → meshWeights k c b D r / meshWidth n k ≤ -s)
    (hv : v ≤ 4*(n+1:ℝ)*‖D i‖) : v ≤ -2*c*b*s := by
  obtain ⟨r,hr,hm,hi⟩ := gap_cover hk i hx
  have h := hs r hm hi
  rw [meshWeights, mesh_density hk c b D hr] at h
  calc
    _ ≤ 4*(n+1:ℝ)*‖D i‖ := hv
    _ = (2*c*b)*(2*(n+1:ℝ)*(‖D i‖/(c*b))) := by field_simp; ring
    _ ≤ (2*c*b)*(-s) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

def BaseWeights (n k : ℕ) (c b : ℝ) (W : Fin (10*(n+1)*k) → ℝ) : Prop :=
  (∀ r, 0 ≤ W r ∧ W r ≤ Real.sqrt (meshWidth n k)) ∧ (∑ r, W r) ≤ c*b^6

theorem mesh_base (hk : 0 < k) (hc : 0 < c) (hb : 0 < b)
    (hf : (n+1:ℝ)*(c*b^6)^2 ≤ 2*k)
    {D : Fin n → E} (hd : ∑ i, ‖D i‖ ≤ c^2*b^7) :
    BaseWeights n k c b (meshWeights k c b D) := by
  have ht : (∑ i, ‖D i‖) / (c*b) ≤ c*b^6 :=
    (div_le_iff₀ (mul_pos hc hb)).mpr (hd.trans_eq (by ring))
  have hs : c*b^6 / (4*k) ≤ Real.sqrt (meshWidth n k) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, meshWidth]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hk' : (0:ℝ) ≤ k := by positivity
    linarith only [mul_le_mul_of_nonneg_right hf hk']
  refine ⟨?_,(mesh_sum hk c b D).trans_le ht⟩
  intro r
  unfold meshWeights
  by_cases hr : ∃ i : Fin n, r.val ∈ gapCells k i
  · obtain ⟨i,hi⟩ := hr
    rw [mesh_inside c b D hi]
    have hi' : ‖D i‖ ≤ ∑ j, ‖D j‖ :=
      single_le_sum (fun j _ => norm_nonneg (D j)) (mem_univ i)
    exact ⟨by positivity, (div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hi' (mul_pos hc hb).le).trans ht) (by positivity)).trans hs⟩
  · rw [mesh_outside c b D (not_exists.mp hr)]
    exact ⟨le_rfl,Real.sqrt_nonneg _⟩

/-- For any prescribed upper bound on the mesh width, choose the precision
uniformly in all vector-valued mean jumps satisfying the bound from (6.3). -/
theorem mesh_of_trace (n : ℕ) {A η : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hsmall : A*c^3 ≤ 1) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < k ∧ 0 < meshWidth n k ∧ meshWidth n k < η ∧
      ∀ D : Fin n → E, (∑ i, ‖D i‖) ≤ A*c^5*b^7 →
        BaseWeights n k c b (meshWeights k c b D) := by
  obtain ⟨k₀,h₀⟩ := exists_nat_gt (max (1/η) ((n+1:ℝ)*(c*b^6)^2))
  refine ⟨k₀,fun k hk => ?_⟩
  have hh := h₀.trans_le (show (k₀:ℝ) ≤ k by exact_mod_cast hk)
  have h₁ := (le_max_left _ _).trans_lt hh
  have h₂ := (le_max_right _ _).trans_lt hh
  have hk' : 0 < (k:ℝ) := (one_div_pos.mpr hη).trans h₁
  have hkp : 0 < k := by exact_mod_cast hk'
  refine ⟨hkp,mesh_width_pos _ hkp,?_,?_⟩
  · apply (div_lt_iff₀ (show 0 < 8*((n:ℝ)+1)*k by positivity)).mpr
    rw [mul_comm η]
    apply (div_lt_iff₀ hη).mp
    exact h₁.trans_le (le_mul_of_one_le_left hk'.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  intro D hD
  apply mesh_base hkp hc hb (by linarith only [h₂,hk'])
  refine hD.trans ?_
  calc
    _ = A*c^3*(c^2*b^7) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hsmall

end Glass
