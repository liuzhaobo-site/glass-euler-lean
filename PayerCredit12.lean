import PayerPoint12
import PayerIntegral12
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}





variable {m : ℕ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {hm : 0 < m}



variable (site : SiteRun γ V T F H₀ φ r S y J τ)
    {Q : ν → ℝ} (hq : ∀ j, 0 ≤ Q j)
    (hcredit : ∀ j, ∀ t ∈ Icc (0:ℝ) H, payerWeight hm z P (y j) t * F.k.m j t ≤ Q j)
    (hf : √(meshWidth 0 N) ≤ 1/(m:ℝ))
    (hT : 0 < T)

include site hcredit hf hT in
theorem debit_slices
    (sp : Spend F.a F.d F.k F.P (stateMatrix γ (reference γ) 0 0) T) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) H),
      (∑ l, weightedDebit hm z P F l t) ≤
        (8^8 * (2*T/(stateMatrix γ (reference γ) 0 0))) *
          (stationaryCredit F.k Q hq).overlap F.d t := by
  let K := stationaryCredit F.k Q hq
  let C := 8^8 * (2*T/(stateMatrix γ (reference γ) 0 0))
  let U := fun l t => payerWeight hm z P (F.a.X l t) t
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  filter_upwards [ae_restrict_mem measurableSet_Icc,sp.rate_slices,site.weights,
    (K.band_product_integrable F.d).prod_right_ae] with t ht hi hr hd
  let f := fun l x => U l t * max (-(F.P t x).rate (la l)) 0
  have hfi (l : Fin L) : Integrable (f l) :=
    ((hi (la l)).neg.sup (integrable_zero _ _ _)).const_mul (U l t)
  have hx := integral_mono_ae (integrable_finsetSum Finset.univ fun l _ => hfi l)
    (hd.const_mul C) (by
      filter_upwards [hr] with x hrow
      obtain ⟨R,_,_,_,he,hR,hsite,_,hdest,_⟩ := hrow
      change (∑ l, U l t * max (-(F.P t x).rate (la l)) 0) ≤ _
      rw [he]
      exact weighted_debit (U := fun l => U l t) hR hh hT.le (F.a.density_pos ht x)
        (F.d.density_pos ht x) (F.k.density_pos ht x) (K.density_pos ht x)
        (fun _ => payer_nonneg _ _ _ _ _)
        (paid_contact hm hf ht site.plan (hsite.step hdest) hq (fun j => hcredit j t ht)))
  rw [integral_finsetSum _ (fun l _ => hfi l),integral_const_mul] at hx
  simp only [f,integral_const_mul] at hx
  exact hx

include site hcredit hf hT in
/-- Total credit assigned to new compensators. No launch-time
measurability or choice of a maximizing time enters the bound. -/
theorem payer_credit
    (hH : 0 ≤ H) (hv : 0 < V)
    (hs : 24 * spendCoeff (stateMatrix γ (reference γ) 0 0) T * V < 1)
    (hp : Listed F m P) (hQ : ∀ j, 0 ≤ Q j) :
    ∃ B : Fin L → ℝ, (∀ l, 0 ≤ B l) ∧
      (∑ l, B l) ≤ (8^8*(8^8*(2*T/(stateMatrix γ (reference γ) 0 0)))*4)*V*(∑ j, Q j) ∧
      ∀ l ∈ J, ∀ t ∈ Icc (0:ℝ) H, ∀ x, |F.a.X l t-x| ≤ 2*meshWidth 0 N →
        payerWeight hm z P x t * F.a.m l t ≤ B l := by
  let K := stationaryCredit F.k Q hQ
  let C := 8^8 * (2*T/(stateMatrix γ (reference γ) 0 0))
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := exp_pos _
  have hc : 0 ≤ C := by unfold C; positivity
  have sp := spend_of_rows site.physical.cost hh hT.le (site.ba hH hT) site.bd site.bk site.rows
  have he := sp.total hv hh hT.le hs site.initial H (right_mem_Icc.mpr hH)
  have hb := TrialBand.band_bounds _ _ _ hH hv hs he
  let g := weightedDebit hm z P F
  have hgi (l : Fin L) : IntegrableOn (g l) (Icc 0 H) := weightedDebit_integrable hm z hp sp l
  refine ⟨fun l => 8^8 * ∫ t in Icc 0 H, g l t,fun l => mul_nonneg (by norm_num)
    (integral_nonneg (weightedDebit_nonneg hm z P F l)),?_,?_⟩
  · have h := integral_mono_ae (integrable_finsetSum Finset.univ fun l _ => (hgi l).integrable)
      ((K.overlap_integrable F.d).integrable.const_mul C) (debit_slices site hQ hcredit hf hT sp)
    rw [integral_finsetSum _ (fun l _ => (hgi l).integrable),integral_const_mul] at h
    have hcross := credit_cross F.k F.d hH Q hQ hb.td
    refine (le_of_eq (Finset.mul_sum _ _ _).symm).trans ?_
    exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hcross hc))
      (by norm_num : (0:ℝ) ≤ 8^8)).trans_eq (by unfold C; ring)
  intro l hl t ht x hx
  have hw := Real.sqrt_le_one.mpr (site.plan.small.2.trans (by norm_num : (1:ℝ)/16 ≤ 1))
  have hw' : meshWidth 0 N ≤ √(meshWidth 0 N) := by
    simpa [Real.mul_self_sqrt site.plan.small.1.le] using mul_le_mul_of_nonneg_right hw (sqrt_nonneg (meshWidth 0 N))
  have hn : |x - F.a.X l t| ≤ 5 * √(meshWidth 0 N) := by
    rw [abs_sub_comm]
    linarith only [hx,hw',sqrt_nonneg (meshWidth 0 N)]
  refine (mul_le_mul_of_nonneg_right (payer_close hm z P t hf hn) (F.a.pos l t ht)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (backwardDebit hm z hp sp site.plan ht
    (site.backwards l hl t ht)) (by norm_num)




end RateMap
end Glass.Reverse12.Weighted

