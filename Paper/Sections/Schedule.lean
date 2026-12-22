import Paper.Defs.Gas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr

noncomputable section
open Real Finset
namespace Glass

/-- Cell index k is an integer since the auxiliary grid reaches negative x. -/
def startD (H : ℝ) (j : ℕ) (k : ℤ) : ℝ :=
  H/2 + 32 / 2^j * ((k : ℝ) + 7/2)
def dyadic (H : ℝ) (j : ℕ) (y : ℝ) : ℝ := startD H j ⌊2^j * y⌋
def generationMass (c b : ℝ) (j : ℕ) := √c * (b / 4^j)^3

theorem start_lattice {j n : ℕ} (hj : j < n) (H : ℝ) (k : ℤ) :
    ∃ z : ℤ, startD H j k = H/2 + 32 / 2^n * z := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n from hj)
  refine ⟨(2:ℤ)^m * (2*k+7),?_⟩
  unfold startD
  rw [hm, pow_add, pow_succ]
  push_cast
  field_simp

theorem dyadic_separation {i j n : ℕ} (hi : i < n) (hj : j < n)
    {H x y : ℝ} (hne : dyadic H i x ≠ dyadic H j y) :
    32 / (2:ℝ)^n ≤ |dyadic H i x - dyadic H j y| := by
  unfold dyadic at *
  obtain ⟨a,ha⟩ := start_lattice hi H ⌊2^i * x⌋
  obtain ⟨b,hb⟩ := start_lattice hj H ⌊2^j * y⌋
  rw [ha,hb] at hne ⊢
  have hz : a - b ≠ 0 := sub_ne_zero.mpr (by intro he; rw [he] at hne; contradiction)
  have h : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    have : (1 : ℤ) ≤ |a-b| := by have := abs_pos.mpr hz; omega
    exact_mod_cast this
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 32/(2:ℝ)^n)]
  exact le_mul_of_one_le_right (by positivity) h

theorem dyadic_meeting (H y : ℝ) (j : ℕ) :
    (5/2) / (2:ℝ)^j < (dyadic H j y - H/2)/32 - y ∧
      (dyadic H j y - H/2)/32 - y ≤ (7/2) / (2:ℝ)^j := by
  have a := Int.floor_le ((2:ℝ)^j * y)
  have b := Int.lt_floor_add_one ((2:ℝ)^j * y)
  unfold dyadic startD
  constructor <;> field_simp <;> linarith

theorem generation_next (c b : ℝ) (j : ℕ) :
    generationMass c b j = 64 * generationMass c b (j+1) := by
  unfold generationMass
  rw [pow_succ]
  field_simp
  ring

theorem generation_tail {c b : ℝ} (hb : 0 ≤ b) (j n : ℕ) :
    ∑ k ∈ range n, generationMass c b (j+k) ≤ 2 * generationMass c b j := by
  have hpos (i : ℕ) : 0 ≤ generationMass c b i := by unfold generationMass; positivity
  induction n generalizing j with
  | zero => simp [hpos]
  | succ n ih =>
    rw [sum_range_succ']
    rw [Nat.add_zero]
    have eq : (fun k : ℕ => generationMass c b (j+(k+1))) = (fun k => generationMass c b (j+1+k)) := by
      funext k
      congr 1
      omega
    rw [eq]
    linarith [ih (j+1), generation_next c b j, hpos (j+1)]

/-- Absorb the quadratic entry term uniformly in the generation index. -/
theorem share_absorb {B V C M W e : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hV : 0 ≤ V) (hsmall : 4*C*V^4 ≤ 1) (hBV : B ≤ 2*V)
    (he : e ≤ C*M) (hentry : B ≤ C*M+C*V^3*B^2+e) (hw : W ≤ C*B^2) :
    W ≤ 16*C^3*M^2 := by
  have h1 : C*V^3*B^2 ≤ B / 2 := by
    have ha := mul_le_mul_of_nonneg_left hBV (show 0 ≤ C*V^3*B by positivity)
    linarith [mul_le_mul_of_nonneg_right hsmall hB]
  have h2 : B ≤ 4*C*M := by linarith
  calc
    W ≤ C*B^2 := hw
    _ ≤ C*(4*C*M)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB h2 _) hC
    _ = _ := by ring

end Glass
