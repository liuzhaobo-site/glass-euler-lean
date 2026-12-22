import Paper.Sections.MeshLoss

/-! §§7.4, 9.3. Specify the actual cut correction in the a,k equation.
Only active rows are compared with their unprojected targets. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

abbrev CellRowsAt (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) ≃ ν) (t x : ℝ) (M : Labels (Fin L) κ ν → GasMatrix)
    (Tad : Fin L → κ → GasMatrix) (Tak : Fin L → ν → GasMatrix) (Tkd : ν → κ → GasMatrix)
    (adOn : Fin L → κ → Prop) (akOn : Fin L → ν → Prop) (kdOn : ν → κ → Prop) : Prop :=
  (F.P t x).Equations γ (stateMatrix γ (F.U t x) 0 0)
    (fun j => bandsQ F.a F.d F.k t j x) (F.v t) (F.R t) M
    (fun l k => cellCorrection γ F.a F.U H₀ N (r.symm k) l t x)
    Tad Tak Tkd adOn akOn kdOn

def CellEquations (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) ≃ ν) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ M Tad Tak Tkd adOn akOn kdOn,
      SliceColumns F.a F.d F.k (F.P t x) γ t (fun y => stateMatrix γ (F.U t y)) M ∧
      CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn

variable {F : MeshRun (Fin L) κ ν N n H} {H₀ : ℝ → ℝ} {r : Fin (10*N) ≃ ν}
    {t x : ℝ} {M : Labels (Fin L) κ ν → GasMatrix}
    {Tad : Fin L → κ → GasMatrix} {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : Fin L → κ → Prop} {akOn : Fin L → ν → Prop} {kdOn : ν → κ → Prop}

theorem CellEquations.book (he : CellEquations γ F H₀ r) :
    BookEquations F.a F.d F.k F.P γ F.U F.v F.R := by
  filter_upwards [he] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨M,Tad,Tak,Tkd,adOn,akOn,kdOn,hs,hr⟩ := hx
  exact ⟨M,fun l k => cellCorrection γ F.a F.U H₀ N (r.symm k) l t x,
    Tad,Tak,Tkd,adOn,akOn,kdOn,hs,hr⟩

theorem CellRowsAt.ak_balance (he : CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn)
    (u : Fin (10*N)) (l : Fin L) (hon : akOn l (r u)) :
    ‖Tak l (r u) - (mixB (stateMatrix γ (F.U t x) 0 0)
      (fun j => bandsQ F.a F.d F.k t j x) (F.v t) (F.R t) (la l) (lk (r u)) -
      cellCorrection γ F.a F.U H₀ N u l t x)‖ =
    projectionLoss (paidRadius γ F r u l t x) (cellCorrection γ F.a F.U H₀ N u l t x) := by
  rw [((he.ak l (r u)).1 hon).2.1,r.symm_apply_apply,sub_sub_sub_cancel_left]
  rfl

theorem CellRowsAt.ak_sum (he : CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn)
    (u : Fin (10*N)) :
    (∑ l ∈ Finset.univ.filter (fun l => akOn l (r u)),
      ‖Tak l (r u) - (mixB (stateMatrix γ (F.U t x) 0 0)
        (fun j => bandsQ F.a F.d F.k t j x) (F.v t) (F.R t) (la l) (lk (r u)) -
        cellCorrection γ F.a F.U H₀ N u l t x)‖) ≤
    projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x := by
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro l _
  split
  · next hon => exact (he.ak_balance u l hon).le
  exact norm_nonneg _

theorem CellEquations.ak_sum (he : CellEquations γ F H₀ r) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ M Tad Tak Tkd adOn akOn kdOn,
      SliceColumns F.a F.d F.k (F.P t x) γ t (fun y => stateMatrix γ (F.U t y)) M ∧
      CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn ∧
      ∀ u : Fin (10*N),
      (∑ l ∈ Finset.univ.filter (fun l => akOn l (r u)),
        ‖Tak l (r u) - (mixB (stateMatrix γ (F.U t x) 0 0)
          (fun j => bandsQ F.a F.d F.k t j x) (F.v t) (F.R t) (la l) (lk (r u)) -
          cellCorrection γ F.a F.U H₀ N u l t x)‖) ≤
      projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x := by
  filter_upwards [he] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨M,Tad,Tak,Tkd,adOn,akOn,kdOn,hs,hr⟩ := hx
  exact ⟨M,Tad,Tak,Tkd,adOn,akOn,kdOn,hs,hr,hr.ak_sum⟩

end Glass
