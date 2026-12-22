import Paper.Sections.AllocationTrial
import Paper.Sections.EndpointCells

/-! §8.5. Once acoustic labels vanish in the open physical interval,
the remaining column is exactly the stationary one. This gives constant
pressure and velocity, and the derivative of the terminal entropy. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator ContDiff
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {H γ : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {p : State} {U : Path} {A : ℝ → GasMatrix}
    {v m : ℝ → Labels ι κ ν → ℝ} {R : ℝ → Labels ι κ ν → GasMatrix}

theorem BookMotion.terminal_state (hm : BookMotion a d k γ p U A v m R) (hH : 0 ≤ H)
    (ha : ∀ x ∈ Ioo (0:ℝ) 1, ∀ l, a.labelDensity H x l = 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, d.labelDensity H x i = 0) :
    ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun y => stateMatrix γ (U H y))
      (stateMatrix γ (U H x) * (bandDensity k.X k.m k.φ H x • gasGenerator γ 0 (-1) 0)) x := by
  intro x hx
  have ht : H ∈ Icc 0 H := right_mem_Icc.mpr hH
  have he : mixR (fun i => bandsQ a d k H i x) (R H) =
      bandDensity k.X k.m k.φ H x • gasGenerator γ 0 (-1) 0 := by
    rw [mixR,Fintype.sum_sum_type,Fintype.sum_sum_type]
    change (∑ l, a.labelDensity H x l • R H (la l)) +
      (∑ i, d.labelDensity H x i • R H (ld i)) +
      (∑ r, k.labelDensity H x r • R H (lk r)) = _
    simp only [ha x hx,hd x hx,zero_smul,Finset.sum_const_zero,zero_add,
      fun r => (hm.fixed H ht r).1,← Finset.sum_smul]
    rfl
  rw [← he]
  exact hm.spatial H ht x

theorem BookMotion.terminal_coordinates (hm : BookMotion a d k γ p U A v m R)
    (hg : 1 < γ) (hH : 0 ≤ H)
    (ha : ∀ x ∈ Ioo (0:ℝ) 1, ∀ l, a.labelDensity H x l = 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, d.labelDensity H x i = 0) :
    ∃ q u : ℝ, ∀ x ∈ Ioo (0:ℝ) 1,
      U H x = gasState γ q u (entropy γ (U H x)) ∧
      pressure γ (U H x) = exp q ∧ U H x 1 = u ∧
      HasDerivAt (fun y => entropy γ (U H y)) (-bandDensity k.X k.m k.φ H x) x := by
  obtain ⟨q,u,hs⟩ := stationary_slice (U := U H) (Q := bandDensity k.X k.m k.φ H) hg
    (fun x _ => hm.physical H (right_mem_Icc.mpr hH) x) (fun _ _ => rfl)
    (hm.terminal_state hH ha hd)
  refine ⟨q,u,fun x hx => ?_⟩
  obtain ⟨he,hder⟩ := hs x hx
  exact ⟨he,by rw [he,gasState_pressure hg],by rw [he]; rfl,hder⟩

/-- Connect the stationary slice to Lemma 6.1 using the trial's actual
terminal mass bound. Smoothness, support and the cell budgets refer
only to the stationary density. -/
theorem BookMotion.terminal_endpoint {N : ℕ} {c b C : ℝ} {w : Weights N c b}
    (hm : BookMotion a d k γ p U A v m R) (hg : 1 < γ) (hH : 0 ≤ H)
    (ha : ∀ x ∈ Ioo (0:ℝ) 1, ∀ l, a.labelDensity H x l = 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∀ i, d.labelDensity H x i = 0)
    (hc : ContDiff ℝ ∞ (bandDensity k.X k.m k.φ H))
    (hs : Function.support (bandDensity k.X k.m k.φ H) ⊆ Ioo (-(1:ℝ)/4) (5/4))
    (htotal : k.total H ≤ C*b^6)
    (hw : ∀ i : Fin (10*N), ∀ x ∈ meshCell 0 N i.val, x ∈ Ioo 0 1 →
      w.val i / meshWidth 0 N ≤ bandDensity k.X k.m k.φ H x) :
    ReverseEndpoint γ C b w (U H) := by
  have ht : H ∈ Icc 0 H := right_mem_Icc.mpr hH
  exact reverse_endpoint hg (fun x _ => hm.physical H ht x) (fun _ _ => rfl)
    (hm.terminal_state hH ha hd) hc
    (fun x => Finset.sum_nonneg fun r _ => k.density_pos ht x r)
    hs ((k.density_total ht).2.trans htotal) hw

end Glass
