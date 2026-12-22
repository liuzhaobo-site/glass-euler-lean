import Paper.Sections.CellEstimate
import Paper.Sections.PrescribedCells
import Paper.Sections.ReverseRuns

/-! §9.2. Generation zero has the external weights, and one principal
d wave is associated to each cell. The associations may repeat. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
    {c b : ℝ} {J : Finset ι}

abbrev CellTag (ι : Type) (N n : ℕ) := Fin (n+1) → Fin (10*N) → ι
abbrev MeshRun (ι κ ν : Type) (N n : ℕ) (H : ℝ) := TrialRun ι κ ν (Fin (10*N)) (n+1) H
abbrev MeshInput (N n : ℕ) (J : Finset ι) (H c b : ℝ) :=
  SlotInput N J (n+1) (Fin (10*N)) H c b


def FirstPass (γ : ℝ) (J : Finset ι) (tag : CellTag ι N n) (W : Weights N c b)
    (F : MeshRun ι κ ν N n H) : Prop :=
  F.W 0 = W.val ∧ ∃ (y : ν → ℝ) (O : Finset κ) (φ : ℝ → ℝ),
    (∀ r, y r ∈ Icc (-(1:ℝ)/8) (9/8)) ∧
    MeshAssignments F.a F.d F.k F.P y J O φ (meshWidth 0 N) F.τ F.y ∧
    ∀ u : Fin (10*N), ∃ (r : ν) (i : κ),
      y r = meshCenter N u ∧ F.y (tag 0 u) = meshCenter N u ∧
      F.d.m i 0 = b ∧ F.d.X i (F.τ (tag 0 u)) = meshCenter N u ∧
      ActiveCell F.a F.d F.k F.P γ F.U F.v F.R φ (meshWidth 0 N) (meshCenter N u)
        (tag 0 u) i r

variable {tag : CellTag ι N n} {F : MeshRun ι κ ν N n H} {W : Weights N c b}

theorem FirstPass.assigned (hf : FirstPass γ J tag W F) : Assigned F J := by
  obtain ⟨_,y,O,φ,hy,hm,_⟩ := hf
  exact ⟨y,O,φ,meshWidth 0 N,hy,hm⟩

theorem first_prescribed (hg : 1 < γ) (hp : p 1 = 0) (hH : 512 ≤ H) :
    ∃ ε c₁ : ℝ, 0 < ε ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
      {J : Finset ι} {tag : CellTag ι N n} {F : MeshRun ι κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))},
      0 < N → F.Valid γ p c b → FirstPass γ J tag W F →
      F.Seeded J z tag → F.update J c b = z → Prescribed F W := by
  let h := stateMatrix γ p 0 0
  have hh : 0 < h := exp_pos _
  obtain ⟨η,C,hη,hC,he⟩ := cell_estimate hg hp hH
  have hpos := amountCoeff_pos hg hh hC 1
  refine ⟨min 1 (η/11),min 1 ((amountCoeff γ h C 1)^2),by positivity,by positivity,
    min_le_left _ _,?_⟩
  intro b hb c hc ι κ ν _ _ _ N n J tag F W z hN hv hf hi hz
  obtain ⟨heq,y,O,φ,hy,hm,hu⟩ := hf
  have hb' := hb.1
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb.2
  obtain ⟨hc₁,hc'⟩ := le_min_iff.mp hc.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc₁).2
  norm_num at h₀
  obtain ⟨hX,hcomp,_⟩ := F.fixed z hi.initial hz
  have plan := hm.plan hX
  have hn := (plan.fixed hcomp).2
  have hreal := hi.realized hz
  refine prescribed_cells hg hh hC hc.1 hb.1 hc' hN hm.kernel ?_
  intro u
  let l := tag 0 u
  have hl : l ∉ J := (hi.covers l).mpr ⟨0,u,rfl⟩
  obtain ⟨r,i,hr,hcell,hd,hY,hactive⟩ := hu u
  obtain ⟨ht,_,ht'⟩ := hm.target l hl
  have hcross := he (11*b) ⟨by positivity,by linarith⟩ hv.motion hv.rows hv.ba hv.bd hv.bk
    hv.eq h₀ hactive (hn l hl) (hm.left l).1 (hm.right i).1 hm.small ht ht'
    ((hX l).trans hcell) hY
  have hlast : H ∈ Icc 0 H := ⟨by linarith,le_rfl⟩
  refine ⟨r,l,i,F.τ l,((hm.stationary r).2.2 H hlast).trans hr,
    (hm.stationary r).2.1,?_,hcross.2⟩
  have hma : F.a.m l 0 = scaledTarget W.val (generationMass c b 0) u := by
    rw [← heq]
    exact hreal 0 u
  rw [← hma]
  have hpair := hcross.1
  rw [hd] at hpair
  exact hpair

end Glass
