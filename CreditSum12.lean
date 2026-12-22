import BirthCredit12

/-! Integrate the weighted stationary estimate against four transverse
products. Time-independent caps still have exactly the same trajectories
and the same normalized shapes as the original two families. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T C E t x : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y : ν → ℝ}
    {B : Fin L → ℝ} {R : ν → ℝ} {w : ν → ℝ → ℝ}

def cloud {ι : Type} [Fintype ι] {i : SpeedBand} (a : TrialBand ι i H) (t x : ℝ) :=
  ∑ l, a.labelDensity t x l

set_option maxHeartbeats 500000 in
theorem sum_credit_rates (f : FiniteRun γ V T F H₀ φ r S y)
    (hH : 0 ≤ H) (hT : 0 < T) (hV : 0 < V)
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hB : ∀ l, 0 ≤ B l) (hR : ∀ j, 0 ≤ R j)
    (hw : ∀ j t, 0 ≤ w j t)
    (hi : ∀ j, IntegrableOn (fun t => w j t * |spaceRate F.P (lk j) t|) (Icc 0 H))
    (he : ∀ j, R j = credit H (w j) (spaceRate F.P (lk j)))
    (hpoint : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      (∑ j, w j t * |(F.P t x).rate (lk j)|) ≤
        C*(cloud F.a t x * cloud F.d t x) + E*(cloud (constBand F.a B hB) t x * cloud F.d t x) +
        36*T*(cloud (constBand F.k R hR) t x * cloud F.a t x) +
        36*T*(cloud (constBand F.k R hR) t x * cloud F.d t x)) :
    (∑ j, R j) ≤ C*(8*V^2) + E*(4*V*∑ l, B l) + 288*T*V*(∑ j, R j) := by
  obtain ⟨sp,q,_⟩ := f.bounds hH hV hT hs
  let A := constBand F.a B hB
  let K := constBand F.k R hR
  have iad := (F.a.overlap_integrable F.d).const_mul C
  have ibd := (A.overlap_integrable F.d).const_mul E
  have ika := (K.overlap_integrable F.a).const_mul (36*T)
  have ikd := (K.overlap_integrable F.d).const_mul (36*T)
  have hstep : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      (∑ j, w j t * |spaceRate F.P (lk j) t|) ≤ C * F.a.overlap F.d t + E * A.overlap F.d t +
        36*T*K.overlap F.a t + 36*T*K.overlap F.d t := by
    filter_upwards [sp.rate_slices,hpoint,(F.a.band_product_integrable F.d).prod_right_ae,
      (A.band_product_integrable F.d).prod_right_ae,(K.band_product_integrable F.a).prod_right_ae,
      (K.band_product_integrable F.d).prod_right_ae] with t hrate h h₁ h₂ h₃ h₄
    let G := fun j x => w j t * |(F.P t x).rate (lk j)|
    have hG (j) : Integrable (G j) := (hrate (lk j)).abs.const_mul _
    have i₁ := h₁.const_mul C
    have i₂ := h₂.const_mul E
    have i₃ := h₃.const_mul (36*T)
    have i₄ := h₄.const_mul (36*T)
    have hx := integral_mono_ae (integrable_finsetSum Finset.univ fun j _ => hG j)
      (((i₁.add i₂).add i₃).add i₄) h
    rw [integral_finsetSum _ (fun j _ => hG j),integral_add' ((i₁.add i₂).add i₃) i₄,
      integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂,integral_const_mul,
      integral_const_mul,integral_const_mul,integral_const_mul] at hx
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hx
    unfold G
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hw j t)
    simpa only [spaceRate,Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x => (F.P t x).rate (lk j)) (μ := volume)
  have h := integral_mono_ae (integrable_finsetSum Finset.univ fun j _ => (hi j).integrable)
    (((iad.add ibd).add ika).add ikd) hstep
  rw [integral_finsetSum _ (fun j _ => (hi j).integrable),
    integral_add' ((iad.add ibd).add ika) ikd,integral_add' (iad.add ibd) ika,
    integral_add' iad ibd,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  have hR' : (∑ j, R j) = ∑ j, ∫ t in Icc 0 H, w j t * |spaceRate F.P (lk j) t| :=
    Finset.sum_congr rfl fun j _ => he j
  have hs' : 0 ≤ 36*T := by positivity
  refine hR'.trans_le (h.trans (le_trans
    (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (F.a.cross_bound F.d (fun h => by cases h)
        (right_mem_Icc.mpr hH) q.ta q.td) hC)
      (mul_le_mul_of_nonneg_left (A.cross_linear F.d (fun h => by cases h) hH q.td) hE))
      (mul_le_mul_of_nonneg_left (K.cross_linear F.a (fun h => by cases h) hH q.ta) hs'))
      (mul_le_mul_of_nonneg_left (K.cross_linear F.d (fun h => by cases h) hH q.td) hs')) ?_))
  unfold A K
  rw [constBand_total _ _ hB hH,constBand_total _ _ hR hH]
  exact le_of_eq (by ring)

end Glass.Reverse12.Weighted
