import BackFixed12
import Paper.Sections.BandCost

/-! Recover the designated matrix equation with the actual principal
mass, including encounters whose left input vanishes. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 370000

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T t x δ A : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {S : Finset κ} {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y : ν → ℝ}
    {J : Finset (Fin L)} {M : Schedule H N S J} {hN : 0 < N}
    {D : Fin L → κ → ℝ}

theorem localIndex_interior (hN : 0 < N) (j : Fin (10*N))
    (hx : |x-meshCenter N j| < meshWidth 0 N/2) :
    x ∈ Icc (-1/8:ℝ) (9/8) ∧ localIndex hN x = j := by
  have hw := mesh_width_pos 0 hN
  have hmono : Monotone (meshEdge 0 N) := by
    intro a b hab
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hw.le) _
  have hi := (meshCenter_half N j).mpr hx.le
  obtain ⟨_,hl,hu,_⟩ := mesh_geometry 0 hN
  have ht : x ∈ Icc (-1/8:ℝ) (9/8) := by
    rw [mem_Icc,← hl,← hu]
    exact ⟨(hmono (Nat.zero_le _)).trans hi.1,hi.2.trans (hmono j.isLt)⟩
  refine ⟨ht,?_⟩
  by_contra hn
  have hb := (meshCenter_half _ _).mp (localIndex_mem hN ht)
  have h₀ := meshCenter_separated hN _ _ hn
  apply h₀.not_gt
  rw [abs_lt]
  constructor <;> linarith only [abs_le.mp hb,abs_lt.mp hx]

omit [Fintype κ] in
theorem routes_skip (M : Schedule H N S J) (hN : 0 < N) (H₀ : ℝ → ℝ)
    (Y : κ → ℝ → ℝ) (ht : t ∈ Ico 0 H) (i : κ) (hi : i ∈ S) :
    (M.routing hN H₀ Y (t,x)).2 i = 0 := by
  obtain ⟨j,hj⟩ := launchTime_step (mesh_width_pos 0 hN) ht
  rw [M.routing_step hN H₀ Y ht hj,Schedule.allocAt]
  split
  · simp only [Schedule.alloc,sendSplit]
    apply Finset.sum_eq_zero
    intro l _
    have hne : M.ordinary j x l ≠ i := fun h => (M.ordinary_spec j l).1 (h.symm ▸ hi)
    simp [atomSplit,hne]
  let b : LaunchSlot H N := (j,⟨0,by omega⟩)
  have hne : (M.d.grid b).val ≠ i := fun h => (M.d.grid b).property (h.symm ▸ hi)
  exact ite_eq_right hne

theorem calculated_rows (hg : 1 < γ) (hc : IsCutProfile H₀)
    (cal : Calibrated γ (stateMatrix γ (reference γ) 0 0) δ A T)
    (hD : ∀ l i, D l i = 0 ∨ D l i = 1)
    (ht : t ∈ Ico 0 H) (e : Slice γ V (stateMatrix γ (reference γ) 0 0) δ F t)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S)) :
    let d := meshData γ F H₀ r M hN D (t,x)
    d.book.JointRules (stateMatrix γ (reference γ) 0 0) T
      (F.a.labelDensity t x) (F.d.labelDensity t x) (F.k.labelDensity t x)
      (meshColumns γ F H₀ S t) d.Tad d.Tak d.Tkd := by
  obtain ⟨hr,hw,_⟩ := solved (r := r) (hN := hN) (M := M) (z := (t,x)) hg hc cal hD ht e hf
  obtain ⟨j,hj⟩ := launchTime_step (mesh_width_pos 0 hN) ht
  rw [M.routing_step hN H₀ F.d.X ht hj] at hw
  exact ⟨M.pairedAt hc hf hj hw,hr.flag,hr.ad,hr.ak,hr.kd⟩

theorem calculated_designated (hg : 1 < γ) (hc : IsCutProfile H₀)
    (cal : Calibrated γ (stateMatrix γ (reference γ) 0 0) δ A T)
    (hD : ∀ l i, D l i = 0 ∨ D l i = 1)
    (ht : t ∈ Ico 0 H) (e : Slice γ V (stateMatrix γ (reference γ) 0 0) δ F t)
    (hf : meshWidth 0 N ≤ launchResolution (Fintype.card S))
    (shape : Shapes F.a F.d F.k y φ (meshWidth 0 N))
    (l : Fin L) (i : κ) (hi : i ∈ S) (flag : D l i = 1) (gate : InGate H t x) :
    let d := meshData γ F H₀ r M hN D (t,x)
    ActiveAD γ (stateMatrix γ (reference γ) 0 0) A (F.a.m l t) (F.d.m i t)
      (leafShape φ ((meshWidth 0 N)^5) (x-F.a.X l t))
      (leafShape φ ((meshWidth 0 N)^5) (x-F.d.X i t)) (d.book.yad l i) := by
  intro d
  let Q := d.book
  let Z := fun x => stateMatrix γ (F.U t x)
  let U := meshColumns γ F H₀ S t
  have ht' := Ico_subset_Icc_self ht
  have hr := calculated_rows (x := x) (r := r) (M := M) (hN := hN) hg hc cal hD ht e hf
  have hs : SliceColumns F.a F.d F.k (Q.register l) γ t Z U := by
    refine ⟨hr.weights.full.2,hr.flag,groupWeight H₀ (meshWidth 0 N)
      (fun i => F.a.X i 0) t,?_,?_,?_,fun _ => rfl⟩
    · intro j m
      unfold groupWeight cutArray
      split
      · exact right_mem_Icc.mpr zero_le_one
      exact cutWeight_range hc _ _ _
    · intro j
      simp only [U,meshColumns,la,Sum.elim_inl,Z]
      congr 1
    · intro j
      by_cases hj : j ∈ S
      · right
        exact ⟨routes_skip (x := x) M hN H₀ F.d.X ht j hj,by simp [U,Z,meshColumns,ld,hj]⟩
      left
      simp [U,Z,meshColumns,ld,hj]
  have hcol := hs.columns hg ht' e.mass
  obtain ⟨g,hl⟩ := hcol.left l
  have hstat : MassColumn γ V Z 0 (-1) 0 (-1) (-1) (U (lk Q.dest)) := hcol.stationary _
  have hout : MassColumn γ V Z (-1) 0 (-1) 0 0 (sumColumn U Q.send) := hcol.out
  have hd : (∑ j, F.d.m j t) ≤ 2*V := by
    have h := F.d.label_total ht'
    simp only [TrialBand.label_mass] at h
    have hb := e.mass
    unfold bandsMass at hb
    linarith only [h,hb,F.a.nonneg_total ht',F.k.nonneg_total ht']
  have his := bandsShape_spec F.a F.d F.k t
  have hin : MassColumn γ V Z (-1) 0 (-1) (-deriv (jump γ) (F.d.m i t))
      (-deriv (jump γ) (F.d.m i t)) (U (ld i)) := by
    simp only [U,meshColumns,ld,Sum.elim_inl,Sum.elim_inr,ite_eq_left hi]
    exact MassColumn.d (fun j => F.d.m j t)
      (fun j x => F.d.φ j (x-F.d.X j t)) i (fun j => F.d.pos j t ht') hd
      (fun j => (his (ld j)).1) (fun j => (his (ld j)).2.1) (fun j => (his (ld j)).2.2)
  have hEq : Q.ad l i • rowColumn (D l i) (U (la l)) (sumColumn U Q.send) (U (ld i)) +
      Q.yad l i • U (lk Q.dest) = d.Tad l i := (hr.ad l i).row_eq
  rw [flag] at hEq
  refine ActiveAD.of_columns e.control cal.1 hl hout hin hstat hEq ?_ ?_
  all_goals
    have hv : F.v t (la l)-F.v t (ld i) ∈ Icc (1/2:ℝ) 3 := by
      constructor <;> linarith [(e.right l).1,(e.right l).2,(e.left i).1,(e.left i).2]
    obtain ⟨hz,he⟩ := (cal.2.2.2.2 _ _ _ (e.plus l).1 (e.minus i).1 (e.scale x)
      (fun j => bandsQ F.a F.d F.k t j x) (F.v t) (F.R t) _ _ hv
      (F.a.density_pos ht' x l) (F.d.density_pos ht' x i)).1 (e.plus l).2 (e.minus i).2
    rw [show d.Tad l i = runMixB γ F t x (la l) (ld i) from ite_eq_left (show (t,x) ∈ openFrame H from ⟨ht,gate⟩)]
  · have h₀ : A * F.a.labelDensity t x l * F.d.labelDensity t x i ≤
        -runMixB γ F t x (la l) (ld i) 0 1 := hz.1
    rwa [TrialBand.labelDensity,TrialBand.labelDensity,(shape.left l).2,(shape.right i).2] at h₀
  change mixB (stateMatrix γ (F.U t x) 0 0) (fun j => bandsQ F.a F.d F.k t j x)
    (F.v t) (F.R t) (la l) (ld i) 2 2 = 0
  rw [he]
  rfl

end Glass.Reverse12.Weighted.RateMap
