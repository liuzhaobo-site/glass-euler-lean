import RefineMass12
import Mass12

/-! A lower comparison that uses the actual allocated rate. We may
add the same nonnegative loss to the source and subtract it from the
linear coefficient. No measurability of a separately chosen row
decomposition is required. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

section Balance
variable {ι κ ν : Type} [Fintype κ] [Fintype ν] {i j j₂ : SpeedBand}
    {H C K V : ℝ} (A : TrialBand ι i H) (D : TrialBand κ j H)
    (B : TrialBand ν j₂ H) (l : ι)

def allowance (C : ℝ) (t x : ℝ) :=
  C * A.labelDensity t x l * (bandDensity D.X D.m D.φ t x + bandDensity B.X B.m B.φ t x)

theorem allowance_integrable (C : ℝ) :
    Integrable (Function.uncurry (allowance A D B l C))
      ((volume.restrict (Icc 0 H)).prod volume) := by
  have hs : MapsTo Prod.fst (Icc 0 H ×ˢ (univ : Set ℝ)) (Icc 0 H) := fun _ h => h.1
  have hc : ContinuousOn (fun z : ℝ × ℝ => C * A.labelDensity z.1 z.2 l)
      (Icc 0 H ×ˢ univ) := continuousOn_const.mul
    (((A.cont l).comp continuousOn_fst hs).mul ((A.shape l).comp_continuousOn
      (continuousOn_snd.sub ((A.lip l).continuousOn.comp continuousOn_fst hs))))
  refine ((D.band_mul_integrable hc).add (B.band_mul_integrable hc)).congr ?_
  exact Eventually.of_forall fun z => by simp only [Pi.add_apply,Function.uncurry,allowance]; ring

theorem rate_ac (A : TrialBand ι i H) (l : ι) {r : ι → ℝ → ℝ}
    (hH : 0 ≤ H) (hr : A.Balances r)
    (he : ∀ t ∈ Icc 0 H, A.m l t = A.signedMass r l t) :
    AbsolutelyContinuousOnInterval (A.m l) 0 H ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv (A.m l) t = r l t := by
  obtain ⟨ha,_,_,hd⟩ := A.signed_balance hr hH l
  have he' : EqOn (A.m l) (A.signedMass r l) (Icc 0 H) := fun _ ht => he _ ht
  refine ⟨ha.congr (by rw [uIcc_of_le hH]; exact he'.symm),?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc] at hd ⊢
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with t ht h
  have hnear : A.m l =ᶠ[𝓝 t] A.signedMass r l := by
    filter_upwards [Icc_mem_nhds h.1 h.2] with s hs
    exact he s hs
  exact hnear.deriv_eq.trans ht

set_option maxHeartbeats 400000 in
theorem rate_allowance (hij : i ≠ j) (hik : i ≠ j₂)
    (hH : 0 ≤ H) (hc : 0 ≤ C) (hK : 8*C*V ≤ K)
    (hd : D.total H ≤ 2*V) (hb : B.total H ≤ 2*V)
    {r : ι → ℝ → ℝ} (hr : A.Balances r)
    (he : ∀ t ∈ Icc 0 H, A.m l t = A.signedMass r l t)
    (u : ℝ → ℝ → ℝ) (hu : ∀ᵐ t ∂volume.restrict (Icc 0 H), Integrable (u t))
    (hv : ∀ t, r l t = ∫ x, u t x)
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, 0 ≤ u t x + allowance A D B l C t x) :
    LowerBalance K H (A.m l) ∧
      ∃ R, StationaryBalance K H (A.m l) R
        (fun t => ∫ x, u t x + allowance A D B l C t x) := by
  have hi := allowance_integrable A D B l C
  have ht := A.pos l 0 (left_mem_Icc.mpr hH)
  obtain ⟨ha,hdm⟩ := rate_ac A l hH hr he
  obtain ⟨hj,hg⟩ := leaf_time_rate D B (i := i) (m := A.m l)
    (u := allowance A D B l C) hij hik hH hc (A.lip l) (A.speed l)
    (A.shape l) (A.compact l) (A.nonneg l) (A.prob l) hd hb (A.cont l)
    hi.integral_prod_left.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
      refine Eventually.of_forall fun x => ?_
      have hz := mul_nonneg (mul_nonneg hc (A.density_pos h x l))
        (add_nonneg (D.density_nonneg t h x) (B.density_nonneg t h x))
      rw [allowance,abs_of_nonneg hz,max_eq_left (A.pos l t h)]
      exact le_rfl)
  let R := leafCoefficient (A.m l) (fun t => ∫ x, allowance A D B l C t x)
  let Source := fun t => ∫ x, u t x + allowance A D B l C t x
  obtain ⟨hri,hrb⟩ := rate_on_subinterval le_rfl hH le_rfl hj
  have hx : (∫ t in (0:ℝ)..H, |-R t|) ≤ K := by simp_rw [abs_neg]; exact hrb.trans hK
  have hs : Source =ᵐ[volume.restrict (Icc 0 H)] fun t => r l t + ∫ x, allowance A D B l C t x := by
    filter_upwards [hu,hi.prod_right_ae] with t h h'
    exact (integral_add h h').trans (by rw [hv]; rfl)
  have hn : ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ Source t :=
    hp.mono fun t h => integral_nonneg_of_ae h
  have ho : ∀ᵐ t ∂volume.restrict (Icc 0 H), deriv (A.m l) t = -R t*A.m l t + Source t := by
    filter_upwards [hdm,hs,hg,ae_restrict_mem measurableSet_Icc] with t hd' hs' hg' h
    rw [hd',hs',hg',max_eq_left (A.pos l t h)]
    change _ = -R t*A.m l t + (r l t + R t*A.m l t)
    ring
  refine ⟨⟨ht,ha,fun t => -R t,hri.neg,?_,hx⟩,fun t => -R t,ha,ht,hri.neg,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mpr
      (((hr.1 l).add hi.integral_prod_left).congr hs.symm),hn,ho,hx⟩
  filter_upwards [ho,hn,ae_restrict_mem measurableSet_Icc] with t he' hn' h
  rw [he',max_eq_left (A.pos l t h)]
  exact le_add_of_nonneg_right hn'

end Balance

end Glass.Reverse12.Weighted
