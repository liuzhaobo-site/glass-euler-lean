import Paper.Sections.InactiveProjection
import Paper.Sections.InsideRates

/-! §§7,9. The allocation equations use fixed columns on each spatial slice. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν]

def meshColumns (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (S : Finset κ) (t : ℝ) : Labels (Fin L) κ ν → GasMatrix :=
  let Z := fun y => stateMatrix γ (F.U t y)
  Sum.elim (Sum.elim
    (principalColumn γ (-1) Z (groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t)
      (fun l => F.a.m l t) (fun l x => F.a.φ l (x-F.a.X l t)))
    (fun i => if i ∈ S then
      principalColumn γ 1 Z (fun i j => if i = j then 1 else 0)
        (fun j => F.d.m j t) (fun j x => F.d.φ j (x-F.d.X j t)) i
      else ordinaryColumn Z (fun x => F.d.φ i (x-F.d.X i t)) (gasGenerator γ (-1) 0 (-1))))
    (fun k => ordinaryColumn Z (fun x => F.k.φ k (x-F.k.X k t)) (gasGenerator γ 0 (-1) 0))

def MeshRows (γ : ℝ) (F : MeshRun (Fin L) κ ν N n H) (H₀ : ℝ → ℝ)
    (r : Fin (10*N) ≃ ν) (tag : CellTag (Fin L) N n)
    (i : Fin (n+1) → Fin (10*N) → κ) (S : Finset κ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
    FullSplit (F.P t x).w ∧ (∀ d ∈ S, (F.P t x).w d = 0) ∧
    (F.P t x).D = assignedFlag tag i ∧
    ∃ Tad Tak Tkd adOn akOn kdOn,
      CellRowsAt γ F H₀ r t x (meshColumns γ F H₀ S t) Tad Tak Tkd adOn akOn kdOn ∧
      ((∃ u : Fin (10*N), x ∈ meshCell 0 N u.val) → MeshSwitch F t x adOn akOn kdOn) ∧
      ∀ u, |x-meshCenter N u| < meshWidth 0 N / 2 →
        (F.P t x).dest = r u ∧ ∀ j, adOn (tag j u) (i j u)

variable {F : MeshRun (Fin L) κ ν N n H} {H₀ : ℝ → ℝ} {r : Fin (10*N) ≃ ν}
    {tag : CellTag (Fin L) N n} {i : Fin (n+1) → Fin (10*N) → κ} {S : Finset κ}

theorem MeshRows.slice (hr : MeshRows γ F H₀ r tag i S) (hc : IsCutProfile H₀) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x,
      SliceColumns F.a F.d F.k (F.P t x) γ t (fun y => stateMatrix γ (F.U t y))
        (meshColumns γ F H₀ S t) := by
  filter_upwards [hr] with t ht
  filter_upwards [ht] with x hx
  refine ⟨hx.1,?_,groupWeight H₀ (meshWidth 0 N) (fun i => F.a.X i 0) t,?_,
    ?_,?_,fun _ => rfl⟩
  · intro l d
    rw [hx.2.2.1,assignedFlag]
    split <;> simp
  · intro l m
    unfold groupWeight cutArray
    split
    · exact right_mem_Icc.mpr zero_le_one
    · exact cutWeight_range hc _ _ _
  · intro l
    simp only [meshColumns,la,Sum.elim_inl]
    congr 1
  · intro d
    by_cases hd : d ∈ S
    · right
      exact ⟨hx.2.1 d hd,by simp [meshColumns,ld,hd]⟩
    · left
      simp [meshColumns,ld,hd]

theorem MeshRows.allocated (hr : MeshRows γ F H₀ r tag i S) (hc : IsCutProfile H₀) :
    AllocatedCells γ F H₀ r := by
  filter_upwards [hr,hr.slice hc] with t ht hs
  filter_upwards [ht,hs] with x hx h
  obtain ⟨_,_,_,Tad,Tak,Tkd,adOn,akOn,kdOn,he,hw,_⟩ := hx
  exact ⟨_,Tad,Tak,Tkd,adOn,akOn,kdOn,h,he,hw⟩

theorem MeshRows.inside (hr : MeshRows γ F H₀ r tag i S) (hc : IsCutProfile H₀) :
    InsideRows γ F tag i H₀ := by
  filter_upwards [hr,hr.slice hc] with t ht hs
  filter_upwards [ht,hs] with x hx h
  obtain ⟨_,_,hd,Tad,Tak,Tkd,adOn,akOn,kdOn,he,_⟩ := hx
  exact ⟨fun l d => by rw [hd],_,fun l k => cellCorrection γ F.a F.U H₀ N (r.symm k) l t x,
    Tad,Tak,Tkd,adOn,akOn,kdOn,h,he,fun _ => rfl⟩

end Glass
