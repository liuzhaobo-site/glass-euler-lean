import Paper.Sections.AllocationTrial
import Paper.Sections.GroupPartial

/-! Specialize (7.7) to the *current* group, with the same global
integral column as in (7.4). No estimate by whole-family mass is
substituted for the square of the local group mass. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass

variable {N : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]
    {γ h δ A B w V t H : ℝ} {Z : ℝ → GasMatrix}
    {F : CrossingBook (Fin N) κ ν} {q v Rv : Labels (Fin N) κ ν → ℝ}
    {R M : Labels (Fin N) κ ν → GasMatrix} {U : Fin N → ν → GasMatrix}
    {Tad : Fin N → κ → GasMatrix} {Tak : Fin N → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : Fin N → κ → Prop} {akOn : Fin N → ν → Prop} {kdOn : ν → κ → Prop}

/-- The ordinary d case has the same entropy column as md=0. -/
theorem RowParameters.local_ad (hrow : RowParameters γ h δ A B) (hg : 1 < γ)
    {H₀ : ℝ → ℝ} (hc : IsCutProfile H₀) {ω : ℝ} (hw : 0 < ω)
    (a : TrialBand (Fin N) .a H) (ht : t ∈ Icc 0 H) (ha : a.total t ≤ 2*V)
    (G : F.Geometry γ h δ w V Z q Rv R M)
    (E : F.Equations γ w q v R M U Tad Tak Tkd adOn akOn kdOn)
    (C : F.Columns γ V Z M)
    (hl : ∀ l, M (la l) = principalColumn γ (-1) Z
      (groupWeight H₀ ω (fun i => a.X i 0) t) (fun i => a.m i t)
      (fun i x => a.φ i (x-a.X i t)) l)
    (md : κ → ℝ)
    (hd : ∀ i, MassColumn γ V Z (-1) 0 (-1)
      (-deriv (jump γ) (md i)) (-deriv (jump γ) (md i)) (M (ld i))) :
    let mI := activeMass (groupWeight H₀ ω (fun i => a.X i 0) t) (fun i => a.m i t)
    ∀ l i, F.yad l i =
      (M (la l) 2 2 + F.D l i * deriv (jump γ) (md i)) * F.ad l i ∧
      0 ≤ M (la l) 2 2 * F.ad l i ∧
      M (la l) 2 2 * F.ad l i ≤ 4*shockCoeff γ*(mI l)^2*F.ad l i := by
  intro mI
  have hmass : (∑ i, a.m i t) ≤ 2*V :=
    (Finset.sum_le_sum fun i _ => (a.running ht i).2 t (right_mem_Icc.mpr ht.1)).trans ha
  have hprob (i : Fin N) : (∫ x, a.φ i (x-a.X i t)) = 1 := by
    rw [integral_sub_right_eq_self,a.prob]
  have hleft (l : Fin N) : MassColumn γ V Z 1 0 (-1) 0
      (4*shockCoeff γ*(mI l)^2) (M (la l)) := by
    have Hcol := group_mass_column hg hc hw Z 0 (fun i => a.X i 0) (fun i => a.m i t) t l
      (fun i x => a.φ i (x-a.X i t)) (fun i => a.pos i t ht) hmass
      (fun i => integrable_of_integral_eq_one (hprob i)) (fun i x => a.nonneg i _) hprob
    rw [hl,← full_principal hg _ Z 0]
    exact Hcol
  exact (hrow F mI md G E C hleft hd).2.2.2.2

end Glass
