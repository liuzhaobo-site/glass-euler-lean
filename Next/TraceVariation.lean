import Next.ReadyTrace

/-! §6.2. Whole-line oscillation of the data used to recover the outgoing trace. -/
open Set
namespace Glass.ForwardGrid

variable {n j : ℕ} {γ c b R C D : ℝ} {G : ForwardGrid n c b} {a : G.Input}

theorem Ready.oscillation (h : G.Ready R a) (he : G.Estimates γ C D j)
    (hr : 0 ≤ R) (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hC : 0 ≤ C) (x y : ℝ) :
    dist ((b,middleInterp (G.u a.x) x,a.S x - a.z) : ℝ × (ℝ × ℝ) × ℝ)
      (b,middleInterp (G.u a.x) y,a.S y - a.z) ≤ (C+R)*b^6 := by
  have hu : eVariationOn (middleInterp (G.u a.x)) univ ≤ ENNReal.ofReal (C*b^6) := by
    refine (middleInterp_tv _ univ).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (he.2.2.2.2.2.2.1 a.x).trans ?_
    exact mul_le_mul (mul_le_of_le_one_right hC (pow_le_one₀ hc.le hc'))
      (pow_le_pow_of_le_one hb.le hb' (by decide)) (by positivity) hC
  have hs : eVariationOn (fun z => a.S z - a.z) univ ≤ ENNReal.ofReal (R*b^6) := by
    rw [a.shift_tv]
    exact h.2.2.2.2.2.1
  have hu' : BoundedVariationOn (middleInterp (G.u a.x)) univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hs' : BoundedVariationOn (fun z => a.S z - a.z) univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,add_mul]
  refine max_le (by positivity) (max_le ?_ ?_)
  · refine (hu'.dist_le (mem_univ x) (mem_univ y)).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans ?_)
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  · refine (hs'.dist_le (mem_univ x) (mem_univ y)).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans ?_)
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact le_add_of_nonneg_left (by positivity)

end Glass.ForwardGrid
