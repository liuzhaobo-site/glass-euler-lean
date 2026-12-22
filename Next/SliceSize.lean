import Next.BehindSize

open Set Real
namespace Glass.ForwardGrid
variable {γ R c b : ℝ} {n : ℕ} {G : ForwardGrid n c b} {a : G.Input}

theorem Ready.entropy_variation (h : G.Ready R a) (I : Set ℝ) :
    eVariationOn (fun x => a.S x-a.z) I ≤ ENNReal.ofReal (R*b^6) := by
  have he : eVariationOn (fun x => a.S x-a.z) I = eVariationOn a.S I := by
    simp only [eVariationOn,edist_dist,Real.dist_eq,sub_sub_sub_cancel_right]
  rw [he]
  exact (eVariationOn.mono _ (subset_univ I)).trans h.2.2.2.2.2.1

theorem slice_size {q v : Tilt.Plane → ℝ} {d r u l k L Q V : ℝ}
    (hr : 0 < r) (hd : r < d) (hb : 0 < b) (hb' : b ≤ 1) (hL : 0 < L)
    (hQV : |Q| + |V| ≤ L*b)
    (hz : ∀ p ∈ Tilt.strip 1 1 4 8 d r,
      |q (p.2,p.1)-Q| + |v (p.2,p.1)-V| + |exp (q (p.2,p.1))-exp Q| ≤ L*b^6)
    (hl : l ≤ k) (hk : k ≤ 1) (hu : 4+d*(1-l) ≤ u) (hu' : u ≤ 8) :
    (∀ x ∈ Icc l k, |q (u,x)| ≤ 2*L ∧ |v (u,x)| ≤ 2*L) ∧
    exp (q (u,k)) - exp (q (u,l)) ≤ 2*L*b^6 := by
  have h (x) (hx : x ∈ Icc l k) :
      |q (u,x)-Q| + |v (u,x)-V| + |exp (q (u,x))-exp Q| ≤ L*b^6 := by
    refine hz (x,u) ⟨hx.2.trans hk,?_,?_⟩
    · linarith only [hu,mul_le_mul_of_nonneg_left hx.1 (hr.trans hd).le]
    · linarith only [hu',mul_le_mul_of_nonneg_left (hx.2.trans hk) hr.le]
  have hs (x) (hx : x ∈ Icc l k) : |exp (q (u,x))-exp Q| ≤ L*b^6 :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (h x hx)
  constructor
  · intro x hx
    have hb₆ := mul_le_of_le_one_right hL.le (pow_le_one₀ hb.le hb' (n := 6))
    have hl' := hQV.trans (mul_le_of_le_one_right hL.le hb')
    have h₁ := abs_sub_le (q (u,x)) Q 0
    have h₂ := abs_sub_le (v (u,x)) V 0
    rw [sub_zero,sub_zero] at h₁ h₂
    constructor <;> linarith only [h x hx,hb₆,hl',h₁,h₂,abs_nonneg (q (u,x)-Q),
      abs_nonneg (v (u,x)-V),abs_nonneg (exp (q (u,x))-exp Q),abs_nonneg Q,abs_nonneg V]
  · linarith only [(abs_le.mp (hs l (left_mem_Icc.mpr hl))).1,
      (abs_le.mp (hs k (right_mem_Icc.mpr hl))).2]

end Glass.ForwardGrid

