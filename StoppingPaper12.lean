import Pairing12

/-! The stopping clause following (9.4) matters. At the FINAL position
of a first-wave target, the cutoff is the lower cutoff 1/N, not the
order-one value at its assigned meeting. -/
noncomputable section
open Set Real
namespace Glass.Reverse12

variable {γ h a K H ω b σ C d E y A W : ℝ} {Z : ℕ → ℝ} {N : ℕ}
    {P : ℝ → ℕ → ℝ} {φ X ma md B : ℝ → ℝ}

theorem final_theta (hz : Schedule Z) (hN : 0 < N)
    (hH : 2048 ≤ H) (hy : y ∈ Icc (-1/8:ℝ) (9/8))
    (e : Assigned γ h a K H ω (Z 1) y φ X (fun t => P t 1) ma md B) :
    theta hN Z (P H) (X H) = 1/(N:ℝ) := by
  have hh : 0 ≤ H := by linarith
  have h0 := left_mem_Icc.mpr hh
  have h1 := right_mem_Icc.mpr hh
  obtain ⟨u,⟨hu,he⟩,_⟩ := e.flight.unique hH (by rw [hz.first]; constructor <;> norm_num) hy
  have hx := e.through u hu he
  have hy₀ : P 0 1 = H/2 + 32*3 := e.flight.start.trans (by rw [hz.first])
  have hy₁ : P 0 1-P H 1 ≤ 5/4*(H-0) := (e.flight.secants h0 h1 hh).2.2
  have hy₂ : 3/4*(u-0) ≤ P 0 1-P u 1 := (e.flight.secants h0 hu hu.1).2.1
  have hx' := (e.flight.secants hu h1 hu.2).1
  change P u 1 = y at he
  have h : candidate Z (P H) (X H) 1 ≤ 0 := by
    unfold candidate
    rw [hz.first]
    rcases le_total (X H - P H 1) 0 with ha|ha
    · rw [max_eq_right ha]
      linarith only [hy₀,hy₂,hx,hx',he,hH,hy.1]
    rw [max_eq_left ha]
    linarith only [hy₀,hy₁,hy₂,hx,hx',he,hH,hy.1]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hlow := (raw_le hN le_rfl hN).trans h
  rw [theta,max_eq_left (hlow.trans (by positivity : 0 ≤ 1/(N:ℝ))),
    min_eq_right ((one_div_le_one_div_of_le one_pos hn).trans (by norm_num))]

namespace Weighted
variable {κ ν : Type} {k n L : ℕ}
    {F : MeshRun (Fin L) κ ν k n H} {H₀ : ℝ → ℝ} {r : Fin (10*k) ≃ ν}
    {Y : ν → ℝ} {U : Fin (10*k) → ℝ} {c G : ℝ}

theorem AssignedGrid.final_weight (g : AssignedGrid γ F H₀ φ r Y N Z P U b σ C K a h c G) :
    ∃ X μ : Fin (10*k) → ℝ → ℝ,
      (∀ i, ∃ R B md : ℝ → ℝ, StationaryBalance G H (F.k.m (r i)) R B ∧
        Assigned γ h c G H (meshWidth 0 k) (Z 1) (meshCenter k i) φ (X i)
          (fun t => P t 1) (μ i) md B ∧ μ i 0 = targetMass b σ (∑ j, U j) (U i) (meshCenter k i) Z 1) ∧
      (∀ i, theta g.count Z (P H) (X i H) = 1/(N:ℝ)) ∧
      (N:ℝ)^8 * (∑ i, U i) ≤
        (1+C)*(σ*b^3)*exp G * (∑ i, ((theta g.count Z (P H) (X i H))^8)⁻¹ * μ i H) := by
  choose R B e using g.cell
  choose X μ md he hm _ using fun i => (e i).assignments 1 le_rfl g.count
  have hθ (i) := final_theta (P := P) (e i).schedule g.count (e i).horizon (e i).centre (he i)
  refine ⟨X,μ,fun i => ⟨R i,B i,md i,(e i).contact,he i,hm i⟩,hθ,?_⟩
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hu := allocation (d := Z 1-meshCenter k i) g.budget.strength g.budget.scale one_pos
    g.budget.total (g.nonneg i) g.budget.budget
  have hm₁ : 1 ≤ (max (Z 1 - meshCenter k i) 0)^8 := by
    apply one_le_pow₀
    exact le_max_of_le_left (by linarith only [(e i).schedule.first,(e i).centre.2])
  have hbound : U i ≤ (1+C)*(σ*b^3)*μ i 0 := by
    rw [hm i]
    simp only [one_pow, div_one] at hu
    refine (le_mul_of_one_le_left (g.nonneg i) hm₁).trans (hu.trans_eq ?_)
    simp only [targetMass,Nat.cast_one,one_pow,one_mul]
    ring
  have hl := ((he i).target.keep (right_mem_Icc.mpr (by linarith only [(e i).horizon]))).1
  have hkeep : μ i 0 ≤ exp G * μ i H := by
    simpa only [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
      using mul_le_mul_of_nonneg_left hl (exp_pos G).le
  have hc := g.budget.weightCoeff
  have hb := g.budget.strength
  have hs := g.budget.scale
  rw [hθ,one_div,inv_pow,inv_inv]
  refine (mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left hkeep
    (by positivity : 0 ≤ (1+C)*(σ*b^3)))) (by positivity : 0 ≤ (N:ℝ)^8)).trans_eq ?_
  ring

end Weighted
end Glass.Reverse12
