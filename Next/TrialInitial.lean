import Next.TrialLabels
import Next.TrialState
import Next.BranchCompact

/-! §§7.2,8.1,9.1. Initial data for the finite-dimensional system. Before
each ordinary launch its centre has velocity -1 and its mass is zero. -/
noncomputable section
open Set Real
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

abbrev EState (H : ℝ) (N n : ℕ) :=
  State (Fin (count H N n)) (TrialLabels H N n) (Fin (10*N))

variable {H γ c b : ℝ} {N n : ℕ}

def rightStart (H : ℝ) (N n : ℕ) : TrialLabels H N n → ℝ :=
  Sum.elim (DyadicLabel.start H) (fun q => launchCenter N q.2 + launchTime q.1)

def rightBalance (H b : ℝ) (N n : ℕ) : TrialLabels H N n → ℝ :=
  Sum.elim (DyadicLabel.mass b) (fun _ => 0)

def initialState (γ : ℝ) (σ : Order H N n) (x : Branch c b σ) : EState H N n :=
  ((leftStart σ x,rightStart H N n),
    (Sum.elim (Sum.elim (leftBalance σ x) (rightBalance H b N n)) (fun _ => 0),
      stateMatrix γ (reference γ)))

theorem initialState_continuous (γ : ℝ) (σ : Order H N n) :
    Continuous (initialState (c:=c) (b:=b) γ σ) := by
  apply Continuous.prodMk ((continuous_leftStart σ).prodMk continuous_const)
  refine Continuous.prodMk (continuous_pi ?_) continuous_const
  rintro ((i|i)|i)
  · exact (continuous_apply i).comp (continuous_leftBalance σ)
  · exact continuous_const
  · exact continuous_const

theorem initialState_pos (hb : 0 ≤ b) (σ : Order H N n) (x : Branch c b σ) :
    ∀ l, 0 ≤ (initialState γ σ x).2.1 l := by
  rintro ((i|a|q)|i)
  · exact mass_nonneg H N n x.val.2.property (σ i)
  · exact div_nonneg hb (by positivity)
  · exact le_rfl
  · exact le_rfl

theorem rightStart_ordinary {i : TrialLabels H N n}
    (hi : i ∉ DyadicLabel.principals (TrialLabels.embed H N n)) :
    rightStart H N n i =
      (TrialLabels.table H N n).center i + (TrialLabels.table H N n).time i ∧
      rightBalance H b N n i = 0 := by
  cases i with
  | inl a => exact False.elim (hi (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  | inr q =>
    rw [(TrialLabels.slot_spec n q).1,(TrialLabels.slot_spec n q).2]
    exact ⟨rfl,rfl⟩

theorem initialState_on_tie (γ : ℝ) (σ ρ : Order H N n) (x : Domain H c b N n)
    (h : x ∈ chamber σ) (k : x ∈ chamber ρ) (l : Fin (count H N n)) :
    aCenterCLM l (initialState γ σ ⟨x,h⟩) = aCenterCLM l (initialState γ ρ ⟨x,k⟩) ∧
    balanceCLM (la l) (initialState γ σ ⟨x,h⟩) =
      balanceCLM (la (ρ.symm (σ l))) (initialState γ ρ ⟨x,k⟩) := by
  refine ⟨chamber_ties h k l,?_⟩
  change mass H N n x.2.val (σ l) = mass H N n x.2.val (ρ (ρ.symm (σ l)))
  rw [Equiv.apply_symm_apply]

end Glass.LeafTable
