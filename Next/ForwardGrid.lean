import Next.JointReverse
import Paper.Sections.ApproxMatching

/-! Input to §6 from the forward construction. The forward trial is
specified before choosing any reverse path, mesh denominator or update. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace Glass

structure ForwardGrid (n : ℕ) (c b : ℝ) where
  dim : ℕ
  K : Set (AuxSpace dim)
  u : trialDomain n (√c*b) K → Fin (n+1) → ℝ × ℝ
  out : trialDomain n (√c*b) K → CellMeans n
  move : trialDomain n (√c*b) K → K

namespace ForwardGrid
variable {n j : ℕ} {γ c b C D R T : ℝ} (G : ForwardGrid n c b)

def Estimates (γ C D : ℝ) (j : ℕ) : Prop :=
  IsCompact G.K ∧ Convex ℝ G.K ∧ G.K.Nonempty ∧
  Continuous G.u ∧ Continuous G.out ∧ Continuous G.move ∧
  (∀ x, (∑ i, ‖meanJumps (G.u x) i‖) ≤ C*c^5*b^7) ∧
  ForwardErrors γ b c C D j G.out G.move

structure Input where
  x : trialDomain n (√c*b) G.K
  S : ℝ → ℝ
  z : ℝ

def Ready (R : ℝ) (a : G.Input) : Prop :=
  G.move a.x = (⟨a.x.val.2,a.x.property.2⟩ : G.K) ∧
  ContDiff ℝ ∞ a.S ∧ Antitone a.S ∧
  (∀ x ≤ -1/4, a.S x = a.S (-1/4)) ∧
  (∀ x ≥ 5/4, a.S x = a.S (5/4)) ∧
  eVariationOn a.S univ ≤ ENNReal.ofReal (R*b^6) ∧
  (∀ z, ‖deriv (middleInterp (G.u a.x)) z‖ ≤ -2*c*b*deriv a.S z) ∧
  ∀ i, midSamples n a.S i = G.out a.x i + a.z

def Output (γ T C : ℝ) (j : ℕ) (a : G.Input) (F : Path) : Prop :=
  Budget 1 T (reference γ) (C*b) F ∧
  EntropyBudget γ 1 T (reference γ) (C*j*b^3) F ∧
  ∃ q v : ℝ, SliceEq 1 (F T) (fun x => gasState γ q v (a.S x - a.z))

end ForwardGrid

def ForwardConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ R H : ℝ, 0 < R → 0 < H →
  ∃ C D c₁ : ℝ, R ≤ C ∧ H ≤ C ∧ 0 ≤ D ∧ 0 < c₁ ∧
    ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j*b^2 ≤ c →
        ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
          ∃ T : ℝ, 0 < T ∧ T ≤ C*j ∧
          ∃ G : ∀ n : ℕ, ForwardGrid (n+1) c b,
            (∀ n, (G n).Estimates γ C D j) ∧
            ∀ a : ∀ n, (G n).Input, (∀ n, (G n).Ready R (a n)) →
            ∃ F : ℕ → Path, ForwardApprox γ T f F ∧
              ∀ n, (G n).Output γ T C j (a n) (F n)

end Glass
