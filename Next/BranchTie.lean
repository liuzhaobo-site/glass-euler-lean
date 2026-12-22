import Next.BranchFlow
import Next.StateSwap

/-! §§7–8. Tied centres and the permutation of signed balances. -/
noncomputable section
open Set Real MeasureTheory
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

variable {ρ : Order H N n} {B : MatrixField c b ρ}
    {v : Branch c b ρ → ℝ → EState H N n}

def relabel (σ ρ : Order H N n) : Order H N n := ρ.trans σ.symm

theorem initial_relabel (γ : ℝ) (x : Domain H c b N n)
    (h : x ∈ chamber σ) (k : x ∈ chamber ρ) :
    swapState (relabel σ ρ) (initialState γ σ ⟨x,h⟩) = initialState γ ρ ⟨x,k⟩ := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (Prod.ext (funext fun l => ?_) rfl)
  · change x.2.val.1.1 (σ (σ.symm (ρ i))) = x.2.val.1.1 (ρ i)
    rw [Equiv.apply_symm_apply]
  · rcases l with (i|i)|i
    · change mass H N n x.2.val (σ (σ.symm (ρ i))) = mass H N n x.2.val (ρ i)
      rw [Equiv.apply_symm_apply]
    · rfl
    · rfl

def Intertwines (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : MatrixField c b σ) (B : MatrixField c b ρ)
    (p : Branch c b σ) (q : Branch c b ρ) : Prop :=
  ∀ j, ∀ᵐ s ∂volume.restrict (Icc (launchTime j) (launchEnd j)), ∀ y w,
    sampled H₀ hw B j q (swapState (relabel σ ρ) y) s (swapState (relabel σ ρ) w) =
      swapState (relabel σ ρ) (sampled H₀ hw A j p y s w)

theorem Solves.tie (hu : Solves γ H₀ hw A u) (hv : Solves γ H₀ hw B v)
    (hH : 0 ≤ H) {x : Domain H c b N n} {h : x ∈ chamber σ} {k : x ∈ chamber ρ}
    (he : Intertwines H₀ hw A B ⟨x,h⟩ ⟨x,k⟩) :
    EqOn (v ⟨x,k⟩) (fun t => swapState (relabel σ ρ) (u ⟨x,h⟩ t)) (Icc 0 H) := by
  let perm := relabel σ ρ
  apply hv.unique
  · rw [hu.initial]
    exact initial_relabel γ x h k
  · exact (swapState (κ := TrialLabels H N n) (ν := Fin (10*N)) perm).lipschitzWith
      |>.comp_absolutelyContinuousOnInterval (hu.ac hH ⟨x,h⟩)
  intro j
  unfold OnStep
  filter_upwards [hu.step j ⟨x,h⟩,he j] with s hs hs'
  rw [hs']
  exact swapState_hasDerivAt perm hs

end Glass.LeafTable
