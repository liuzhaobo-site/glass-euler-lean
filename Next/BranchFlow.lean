import Next.SampledLocal
import Next.TrialInitial
import Next.StepLaunch

/-! §8.4. Specify the domain of the vector field on each actual sorting
region. Freeze the observed principal centres at the launch itself. -/
noncomputable section
open Set Real Metric MeasureTheory
open scoped Matrix.Norms.Operator NNReal Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {H₀ : ℝ → ℝ}

abbrev principalSet (H : ℝ) (N n : ℕ) :=
  DyadicLabel.principals (TrialLabels.embed H N n)

def readIndex (H : ℝ) (N n : ℕ) :
    Fin (Fintype.card (principalSet H N n)) ≃ ↥(principalSet H N n) :=
  (Fintype.equivFin _).symm

abbrev MatrixField (c b : ℝ) (σ : Order H N n) :=
  LaunchBatch H N → CutPattern (count H N n) → Branch c b σ →
    LaunchWeights N (TrialLabels H N n) → ℝ → EState H N n → EState H N n

variable {σ : Order H N n}

def sampled (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : MatrixField c b σ) :=
  sampledField (TrialLabels.table H N n) H₀ hw (leftStart σ) (Y (readIndex H N n)) A

def atLaunch (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (j : LaunchBatch H N) (u : EState H N n) :=
  fun i => (TrialLabels.table H N n).weights H₀ hw j i (Y (readIndex H N n) u)

structure FieldBounds (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : MatrixField c b σ) (K : ℝ≥0) (z : EState H N n) (R : ℝ) : Prop where
  radius : 0 ≤ R
  initial : ∀ p : Branch c b σ, initialState γ σ p ∈ ball z R
  lip : ∀ j C p y s,
    (p,s) ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) (leftStart σ) C →
    LipschitzOnWith K (A j C p (atLaunch H₀ hw j y) s) (closedBall z R)
  cont : ∀ j C x, x ∈ closedBall z R → ContinuousOn
    (fun q : (Branch c b σ × ℝ) × LaunchWeights N (TrialLabels H N n) =>
      A j C q.1.1 q.2 q.1.2 x)
    {q | q.1 ∈ activeRegion H₀ (meshWidth 0 N) (launchTime j) (launchEnd j) (leftStart σ) C ∧
      ∃ y : EState H N n, q.2 = atLaunch H₀ hw j y}
  inward : InwardSteps (sampled H₀ hw A) (initialState γ σ) z R

structure Solves (γ : ℝ) (H₀ : ℝ → ℝ) (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (A : MatrixField c b σ) (u : Branch c b σ → ℝ → EState H N n) : Prop where
  initial : ∀ p, u p 0 = initialState γ σ p
  cont : ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 H)
  lip : ∀ p, ∃ M, LipschitzOnWith M (u p) (Icc 0 H)
  step : ∀ j p, OnStep (sampled H₀ hw A) j p (u p)
  unique : ∀ p (v : ℝ → EState H N n), v 0 = initialState γ σ p →
    AbsolutelyContinuousOnInterval v 0 H →
    (∀ j, OnStep (sampled H₀ hw A) j p v) → EqOn (u p) v (Icc 0 H)

variable {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {A : MatrixField c b σ}
    {u : Branch c b σ → ℝ → EState H N n}

theorem FieldBounds.solve {K : ℝ≥0} {z : EState H N n} {R : ℝ}
    (h : FieldBounds γ H₀ hw A K z R) (hc : IsCutProfile H₀)
    (hH : 0 ≤ H) (hb : 0 < b)
    (hr : meshWidth 0 N ≤ launchResolution (Fintype.card (principalSet H N n))) :
    ∃ u, Solves γ H₀ hw A u ∧ ∀ p t, t ∈ Icc 0 H → u p t ∈ ball z R := by
  let _ := compact_branch hH hb c σ
  obtain ⟨u,h₀,ht,hl,hi,hd,hu⟩ := sampled_local (F := A)
    (TrialLabels.table H N n) hc hH hw hr (continuous_leftStart σ)
    (continuous_Y (readIndex H N n)) h.radius h.lip h.cont
    (initialState_continuous γ σ) h.initial h.inward
  exact ⟨u,⟨h₀,ht,hl,hd,hu⟩,hi⟩

theorem Solves.ac (h : Solves γ H₀ hw A u) (hH : 0 ≤ H) (p : Branch c b σ) :
    AbsolutelyContinuousOnInterval (u p) 0 H := by
  obtain ⟨_,hl⟩ := h.lip p
  rw [← uIcc_of_le hH] at hl
  exact hl.absolutelyContinuousOnInterval

end Glass.LeafTable
