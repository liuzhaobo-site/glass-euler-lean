import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §8.4. At fixed precision the cut factors are Lipschitz even at a
vanishing group mass. The zero denominator convention is Lean's real division. -/
noncomputable section
open Finset Set
namespace Glass

variable {ι : Type*} [Fintype ι]

def massRatio (m : ι → ℝ) (i j : ι) : ℝ := m i * m j / ∑ l, m l

theorem massRatio_zero {m : ι → ℝ} (hz : ∑ l, m l = 0) (i j : ι) :
    massRatio m i j = 0 := by simp [massRatio,hz]

private theorem share_bounds {m : ι → ℝ} (hm : ∀ l, 0 ≤ m l) (i : ι) :
    m i / (∑ l, m l) ∈ Icc (0:ℝ) 1 ∧ m i / (∑ l, m l) * (∑ l, m l) = m i := by
  have hl := single_le_sum (f := m) (fun l _ => hm l) (mem_univ i)
  rcases ((hm i).trans hl).eq_or_lt with he|he
  · have hi := le_antisymm (hl.trans he.ge) (hm i)
    simp [hi]
  · exact ⟨⟨div_nonneg (hm i) he.le,(div_le_iff₀ he).mpr (by simpa)⟩,
      div_mul_cancel₀ _ he.ne'⟩

/-- Split the difference with shares from opposite vectors. Neither
denominator needs a positive lower bound. The indices may coincide. -/
theorem mass_ratio_lip {m n : ι → ℝ} (hm : ∀ l, 0 ≤ m l) (hn : ∀ l, 0 ≤ n l)
    (i j : ι) :
    |massRatio m i j - massRatio n i j| ≤ 3 * ∑ l, |m l - n l| := by
  let u := m i / ∑ l, m l
  let v := n j / ∑ l, n l
  obtain ⟨hu,he⟩ := share_bounds hm i
  obtain ⟨hv,hf⟩ := share_bounds hn j
  have huv : u*v ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hu.1 hv.1,(mul_le_of_le_one_right hu.1 hv.2).trans hu.2⟩
  have hdiff : massRatio m i j - massRatio n i j =
      u*(m j - n j) + v*(m i - n i) + u*v*((∑ l, n l) - (∑ l, m l)) := by
    rw [show massRatio m i j = u * m j by unfold massRatio u; ring,
      show massRatio n i j = v * n i by unfold massRatio v; ring]
    change u * (∑ l, m l) = m i at he
    change v * (∑ l, n l) = n j at hf
    linear_combination v * he - u * hf
  have hscale {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (b : ℝ) : |a*b| ≤ |b| := by
    rw [abs_mul,abs_of_nonneg ha.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.2
  have hd (k : ι) : |m k-n k| ≤ ∑ l, |m l-n l| :=
    single_le_sum (f := fun l => |m l-n l|) (fun l _ => abs_nonneg _) (mem_univ k)
  have ht : |(∑ l, n l) - (∑ l, m l)| ≤ ∑ l, |m l-n l| := by
    rw [abs_sub_comm,←sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  rw [hdiff]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add ((hscale hu _).trans (hd j))
    ((hscale hv _).trans (hd i))) ((hscale huv _).trans ht)).trans_eq (by ring)

theorem mass_ratio_pospart (m n : ι → ℝ) (i j : ι) :
    |massRatio (fun l => max (m l) 0) i j - massRatio (fun l => max (n l) 0) i j| ≤
      3 * ∑ l, |m l - n l| := by
  refine (mass_ratio_lip (fun l => le_max_right (m l) 0) (fun l => le_max_right (n l) 0)
    i j).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num))
  exact fun l _ => abs_max_sub_max_le_abs (m l) (n l) 0

abbrev MassVector (ι : Type*) := PiLp 1 (fun _ : ι => ℝ)

theorem massRatio_lipschitzOn (i j : ι) :
    LipschitzOnWith 3 (fun m : MassVector ι => massRatio (fun l => m l) i j)
      {m | ∀ l, 0 ≤ m l} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro m hm n hn
  simpa [Real.dist_eq,dist_eq_norm,PiLp.norm_eq_of_L1,Real.norm_eq_abs] using
    mass_ratio_lip (m := fun l => m l) (n := fun l => n l) hm hn i j

theorem massRatio_pospart_lipschitz (i j : ι) :
    LipschitzWith 3 (fun m : MassVector ι => massRatio (fun l => max (m l) 0) i j) := by
  apply LipschitzWith.of_dist_le_mul
  intro m n
  simpa [Real.dist_eq,dist_eq_norm,PiLp.norm_eq_of_L1,Real.norm_eq_abs] using
    mass_ratio_pospart (fun l => m l) (fun l => n l) i j

end Glass
