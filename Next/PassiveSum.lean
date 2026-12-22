import Next.TailPair

open Set
namespace Glass

theorem passive_sum {ι : Type*} [Fintype ι] (x q v l r e : ι → ℝ)
    {a b A V C : ℝ} (hz : ∑ i, (v i-q i) = 0)
    (he : ∀ i, |v i + q i - 2*r i| ≤ e i ∧ |v i - q i - 2*l i| ≤ e i)
    (hs : ∑ i, e i ≤ C*A*V)
    (hr : (∑ i, if x i ≤ b then |r i| else 0) ≤ C*A*V)
    (hl : (∑ i, if a < x i then |l i| else 0) ≤ C*A*V) :
    let f := fun y => acousticPair (leftTailSum x q y,leftTailSum x v y)
    (⨆ y ∈ Icc a b, ENNReal.ofReal ‖f y‖) + eVariationOn f (Icc a b) ≤
      ENNReal.ofReal (20*C*A*V) := by
  intro f
  let L := fun i => if a < x i then |l i| else 0
  let D := fun i => if x i ≤ b then |r i| else 0
  let E := fun i => e i + 2*D i + 2*L i
  have hL (i : ι) : 0 ≤ L i := by unfold L; split <;> simp
  have hD (i : ι) : 0 ≤ D i := by unfold D; split <;> simp
  have hE (i : ι) : 0 ≤ E i := by
    unfold E
    linarith only [(abs_nonneg _).trans (he i).1,hL i,hD i]
  have h₁ (i : ι) (hi : x i ≤ b) : |v i + q i| ≤ E i := by
    have hh := abs_add_le (v i + q i - 2*r i) (2*r i)
    rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    unfold E D
    rw [ite_eq_left hi]
    linarith only [hh,(he i).1,hL i]
  have h₂ (i : ι) (hi : a < x i) : |v i - q i| ≤ E i := by
    have hh := abs_add_le (v i - q i - 2*l i) (2*l i)
    rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    unfold E L
    rw [ite_eq_left hi]
    linarith only [hh,(he i).2,hD i]
  refine (tail_pair x q v E hz hE h₁ h₂).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold E D L
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [hs,hr,hl]

end Glass

