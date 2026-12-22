import Paper.Sections.ProjectionBalance
import Paper.Sections.BookCost

/-! §§7.4 and 9.3. In the allocation mesh all positive crossings
are handled. A zero-density pair can be omitted. Even then its
unprojected correction need not vanish, and the full discrepancy
is charged to the projection loss. -/
noncomputable section
open MeasureTheory Set
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

theorem physical_mesh_cover (hN : 0 < N) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ u : Fin (10*N), x ∈ meshCell 0 N u.val := by
  have h := mesh_geometry 0 hN
  have he : x ∈ Icc (meshEdge 0 N 0) (meshEdge 0 N (0 + 10*N)) := by
    have he' : meshEdge 0 N (10*N) = 9/8 := h.2.2.1
    rw [zero_add,h.2.1,he']
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  obtain ⟨u,hu,hm⟩ := mesh_cover (by positivity) he
  exact ⟨⟨u,by simpa only [zero_add] using (Finset.mem_Ico.mp hu).2⟩,hm⟩

/-- On a covered point only positive-density crossings force the
corresponding row to be enabled. Every stationary label is included. -/
structure MeshSwitch (F : MeshRun (Fin L) κ ν N n H) (t x : ℝ)
    (adOn : Fin L → κ → Prop) (akOn : Fin L → ν → Prop) (kdOn : ν → κ → Prop) : Prop where
  ad : ∀ l i, 0 < F.a.labelDensity t x l → 0 < F.d.labelDensity t x i → adOn l i
  ak : ∀ l k, 0 < F.a.labelDensity t x l → 0 < F.k.labelDensity t x k → akOn l k
  kd : ∀ k i, 0 < F.k.labelDensity t x k → 0 < F.d.labelDensity t x i → kdOn k i

/-- The allocation rule and the equations must refer to the same
row switches and matrices. No activation is required off the mesh. -/
def AllocatedCells (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) ≃ ν) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    ∃ M Tad Tak Tkd adOn akOn kdOn,
      SliceColumns F.a F.d F.k (F.P t x) γ t (fun y => stateMatrix γ (F.U t y)) M ∧
      CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn ∧
      ((∃ u : Fin (10*N), x ∈ meshCell 0 N u.val) → MeshSwitch F t x adOn akOn kdOn)

variable {F : MeshRun (Fin L) κ ν N n H} {H₀ : ℝ → ℝ} {r : Fin (10*N) ≃ ν}
    {t x : ℝ} {M : Labels (Fin L) κ ν → GasMatrix}
    {Tad : Fin L → κ → GasMatrix} {Tak : Fin L → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : Fin L → κ → Prop} {akOn : Fin L → ν → Prop} {kdOn : ν → κ → Prop}

theorem AllocatedCells.equations (ha : AllocatedCells γ F H₀ r) :
    CellEquations γ F H₀ r := by
  filter_upwards [ha] with t ht
  filter_upwards [ht] with x hx
  obtain ⟨M,Tad,Tak,Tkd,adOn,akOn,kdOn,hs,hr,_⟩ := hx
  exact ⟨M,Tad,Tak,Tkd,adOn,akOn,kdOn,hs,hr⟩

private theorem mixB_off {ι : Type} {q v : ι → ℝ} {R : ι → GasMatrix}
    {l i : ι} {h : ℝ} {on : Prop}
    (hl : 0 ≤ q l) (hi : 0 ≤ q i) (hs : 0 < q l → 0 < q i → on) (hoff : ¬ on) :
    mixB h q v R l i = 0 := by
  rcases hl.eq_or_lt with hl|hl
  · simp [mixB,← hl]
  rcases hi.eq_or_lt with hi|hi
  · simp [mixB,← hi]
  exact (hoff (hs hl hi)).elim

abbrev runMixB (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (t x : ℝ) :=
  mixB (stateMatrix γ (F.U t x) 0 0) (fun j => bandsQ F.a F.d F.k t j x) (F.v t) (F.R t)

theorem CellRowsAt.ad_balance (he : CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn)
    (ht : t ∈ Icc 0 H) (hs : MeshSwitch F t x adOn akOn kdOn) (l : Fin L) (i : κ) :
    Tad l i = runMixB γ F t x (la l) (ld i) := by
  by_cases hon : adOn l i
  · exact ((he.ad l i).1 hon).2.1
  rw [((he.ad l i).2 hon).2.2]
  exact (mixB_off (q := fun j => bandsQ F.a F.d F.k t j x) (l := la l) (i := ld i)
    (F.a.density_pos ht x l) (F.d.density_pos ht x i) (hs.ad l i) hon).symm

theorem CellRowsAt.kd_balance (he : CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn)
    (ht : t ∈ Icc 0 H) (hs : MeshSwitch F t x adOn akOn kdOn) (k : ν) (i : κ) :
    Tkd k i = runMixB γ F t x (lk k) (ld i) := by
  by_cases hon : kdOn k i
  · exact ((he.kd k i).1 hon).2.1
  rw [((he.kd k i).2 hon).2.2]
  exact (mixB_off (q := fun j => bandsQ F.a F.d F.k t j x) (l := lk k) (i := ld i)
    (F.k.density_pos ht x k) (F.d.density_pos ht x i) (hs.kd k i) hon).symm

theorem CellRowsAt.ak_projected (he : CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn)
    (ht : t ∈ Icc 0 H) (hs : MeshSwitch F t x adOn akOn kdOn)
    (u : Fin (10*N)) (l : Fin L) :
    Tak l (r u) = runMixB γ F t x (la l) (lk (r u)) -
      clipBall (paidRadius γ F r u l t x) (cellCorrection γ F.a F.U H₀ N u l t x) := by
  by_cases hon : akOn l (r u)
  · rw [((he.ak l (r u)).1 hon).2.1,r.symm_apply_apply]
    rfl
  have hzero : runMixB γ F t x (la l) (lk (r u)) = 0 :=
    mixB_off (q := fun j => bandsQ F.a F.d F.k t j x) (l := la l) (i := lk (r u))
      (F.a.density_pos ht x l) (F.k.density_pos ht x (r u)) (hs.ak l (r u)) hon
  have hr : paidRadius γ F r u l t x = 0 := by
    change ‖runMixB γ F t x (la l) (lk (r u))‖ / 2 = 0
    rw [hzero,norm_zero,zero_div]
  simp [((he.ak l (r u)).2 hon).2.2,hzero,hr,clipBall]

theorem CellRowsAt.ak_balance_all (he : CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn)
    (ht : t ∈ Icc 0 H) (hs : MeshSwitch F t x adOn akOn kdOn)
    (u : Fin (10*N)) (l : Fin L) :
    ‖Tak l (r u) - (runMixB γ F t x (la l) (lk (r u)) -
      cellCorrection γ F.a F.U H₀ N u l t x)‖ =
    projectionLoss (paidRadius γ F r u l t x) (cellCorrection γ F.a F.U H₀ N u l t x) := by
  rw [he.ak_projected ht hs,sub_sub_sub_cancel_left]
  rfl

theorem CellRowsAt.ak_sum_all (he : CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn)
    (ht : t ∈ Icc 0 H) (hs : MeshSwitch F t x adOn akOn kdOn) (u : Fin (10*N)) :
    (∑ l, ‖Tak l (r u) - (runMixB γ F t x (la l) (lk (r u)) -
      cellCorrection γ F.a F.U H₀ N u l t x)‖) =
    projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x :=
  Finset.sum_congr rfl fun l _ => he.ak_balance_all ht hs u l

theorem CellRowsAt.ak_sum_stationary
    (he : CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn)
    (ht : t ∈ Icc 0 H) (hs : MeshSwitch F t x adOn akOn kdOn) :
    (∑ k, ∑ l, ‖Tak l k - (runMixB γ F t x (la l) (lk k) -
      cellCorrection γ F.a F.U H₀ N (r.symm k) l t x)‖) =
    ∑ u, projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x := by
  rw [← Equiv.sum_comp r (fun k => ∑ l, ‖Tak l k - (runMixB γ F t x (la l) (lk k) -
    cellCorrection γ F.a F.U H₀ N (r.symm k) l t x)‖)]
  exact Finset.sum_congr rfl fun u _ => by
    simp only [r.symm_apply_apply]
    exact he.ak_sum_all ht hs u

theorem projectionTotal_off_cell {u : Fin (10*N)} (hx : x ∉ meshCell 0 N u.val) :
    projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x = 0 := by
  simp [projectionTotal,projectionLoss,cellCorrection,indicator_of_notMem hx,clipBall]

private theorem closed_row_eq {on : Prop} {v D f y : ℝ} {A B C S T target : GasMatrix}
    (he : BookEquation on v D f y A B C S T target) :
    f • rowColumn D A B C + y • S = T := by
  by_cases hon : on
  · exact (he.1 hon).2.2
  obtain ⟨rfl,rfl,rfl⟩ := he.2 hon
  simp

/-- No conditions on the speed of a disabled row or on the size of
the initial data are needed for this identity. -/
theorem CrossingBook.Equations.rate_column {ι : Type} [Fintype ι]
    {P : CrossingBook ι κ ν} {h : ℝ} {q v : Labels ι κ ν → ℝ}
    {R M : Labels ι κ ν → GasMatrix} {W : ι → ν → GasMatrix}
    {Tad : ι → κ → GasMatrix} {Tak : ι → ν → GasMatrix} {Tkd : ν → κ → GasMatrix}
    {adOn : ι → κ → Prop} {akOn : ι → ν → Prop} {kdOn : ν → κ → Prop}
    (he : P.Equations γ h q v R M W Tad Tak Tkd adOn akOn kdOn) :
    sumColumn M P.rate =
      (∑ l, ∑ i, Tad l i) + (∑ l, ∑ k, Tak l k) + (∑ k, ∑ i, Tkd k i) := by
  have had (l i) : sumColumn M (P.rowAD l i) = Tad l i := by
    rw [CrossingBook.rowAD,alloc_column,atom_column,atom_column,atom_column]
    exact closed_row_eq (he.ad l i)
  have hak (l k) : sumColumn M (P.rowAK l k) = Tak l k := by
    rw [CrossingBook.rowAK,alloc_column,atom_column,atom_column]
    simpa only [rowColumn,zero_smul] using closed_row_eq (he.ak l k)
  have hkd (k i) : sumColumn M (P.rowKD k i) = Tkd k i := by
    rw [CrossingBook.rowKD,alloc_column,atom_column,atom_column,atom_column]
    exact closed_row_eq (he.kd k i)
  calc
    _ = sumColumn M (fun n => ∑ l, ∑ i, P.rowAD l i n) +
        sumColumn M (fun n => ∑ l, ∑ k, P.rowAK l k n) +
        sumColumn M (fun n => ∑ k, ∑ i, P.rowKD k i n) := by
      simp only [sumColumn,CrossingBook.rate,add_smul,Finset.sum_add_distrib]
    _ = _ := by
      rw [sumColumn_pair M P.rowAD,sumColumn_pair M P.rowAK,sumColumn_pair M P.rowKD]
      simp only [had,hak,hkd]

def runMixSum (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (t x : ℝ) :=
  (∑ l, ∑ i, runMixB γ F t x (la l) (ld i)) +
  (∑ l, ∑ k, runMixB γ F t x (la l) (lk k)) +
  (∑ k, ∑ i, runMixB γ F t x (lk k) (ld i))

theorem CellRowsAt.rate_residual
    (he : CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn)
    (ht : t ∈ Icc 0 H) (hs : MeshSwitch F t x adOn akOn kdOn) :
    ‖sumColumn M (F.P t x).rate - (runMixSum γ F t x -
      ∑ u, ∑ l, cellCorrection γ F.a F.U H₀ N u l t x)‖ ≤
    ∑ u, projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x := by
  let E := fun u l => Tak l (r u) - (runMixB γ F t x (la l) (lk (r u)) -
    cellCorrection γ F.a F.U H₀ N u l t x)
  have heq : sumColumn M (F.P t x).rate - (runMixSum γ F t x -
      ∑ u, ∑ l, cellCorrection γ F.a F.U H₀ N u l t x) = ∑ u, ∑ l, E u l := by
    rw [he.rate_column,runMixSum]
    simp only [E,he.ad_balance ht hs,he.kd_balance ht hs,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp r (fun k => ∑ l, Tak l k),
      Equiv.sum_comp r (fun k => ∑ l, runMixB γ F t x (la l) (lk k)),
      Finset.sum_comm (f := fun k l => Tak l k),
      Finset.sum_comm (f := fun k l => runMixB γ F t x (la l) (lk k))]
    abel
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  exact (norm_sum_le _ _).trans_eq (he.ak_sum_all ht hs u)

theorem AllocatedCells.balance (ha : AllocatedCells γ F H₀ r) (hN : 0 < N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
    ∃ M Tad Tak Tkd adOn akOn kdOn,
      SliceColumns F.a F.d F.k (F.P t x) γ t (fun y => stateMatrix γ (F.U t y)) M ∧
      CellRowsAt γ F H₀ r t x M Tad Tak Tkd adOn akOn kdOn ∧
      (∀ l i, Tad l i = runMixB γ F t x (la l) (ld i)) ∧
      (∀ k i, Tkd k i = runMixB γ F t x (lk k) (ld i)) ∧
      (∀ u, (∑ l, ‖Tak l (r u) - (runMixB γ F t x (la l) (lk (r u)) -
          cellCorrection γ F.a F.U H₀ N u l t x)‖) =
        projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x) ∧
      ‖sumColumn M (F.P t x).rate - (runMixSum γ F t x -
        ∑ u, ∑ l, cellCorrection γ F.a F.U H₀ N u l t x)‖ ≤
        ∑ u, projectionTotal (paidRadius γ F r u) (cellCorrection γ F.a F.U H₀ N u) t x := by
  filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t ht hmem
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem measurableSet_Ioo] with x hx hmx
  obtain ⟨M,Tad,Tak,Tkd,adOn,akOn,kdOn,hsl,he,hact⟩ := hx
  have hs := hact (physical_mesh_cover hN hmx)
  exact ⟨M,Tad,Tak,Tkd,adOn,akOn,kdOn,hsl,he,he.ad_balance hmem hs,
    he.kd_balance hmem hs,he.ak_sum_all hmem hs,he.rate_residual hmem hs⟩

end Glass
