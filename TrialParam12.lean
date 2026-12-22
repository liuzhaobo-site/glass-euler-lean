import MotionParam12

/-! A uniform calibration and construction of the three bands from signed coordinates. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H} {Z : X → ℝ → GasMatrix}



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}

def baseH (γ : ℝ) := stateMatrix γ (reference γ) 0 0

/-- A uniform choice before the label sets, N, and the trial family. -/
structure Constants (γ ρ d C K D V δ a b : ℝ) : Prop extends SpeedRange γ ρ d C K D where
  calibrated : Calibrated γ (baseH γ) δ a b
  size : d ≤ 2*V
  margin : d ≤ δ
  controls : ∀ z : ℝ → Glass.State, Continuous (fun x => stateMatrix γ (z x)) →
    (∀ x, ‖stateMatrix γ (z x) - stateMatrix γ (reference γ)‖ ≤ C*d + ρ) →
    ColumnControl γ V (baseH γ) (fun x => stateMatrix γ (z x)) ∧
    ∀ x, stateMatrix γ (z x) 0 0 ∈ Icc (baseH γ/2) (2*baseH γ)

theorem constants_exist (hg : 1 < γ) : ∃ ρ d C K D V δ a b,
    Constants γ ρ d C K D V δ a b := by
  obtain ⟨ρ,d,C,K,D,h⟩ := row_range hg
  obtain ⟨V,_,hv,_,_,ht⟩ := h.tests
  obtain ⟨δ,a,b,hc⟩ := calibration hg (show 0 < baseH γ from Real.exp_pos _)
  have hd := lt_min h.mass hc.2.1
  refine ⟨ρ,min d δ,C,K,D,V,δ,a,b,h.toSpeedRange.shrink ⟨h.radius,le_rfl⟩
    ⟨hd,min_le_left _ _⟩,hc,(min_le_left _ _).trans hv,min_le_right _ _,?_⟩
  intro z hz hn
  exact ht z hz fun x => (hn x).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (min_le_left d δ) h.bound.le) ρ)

/-- Signed paths, with the launch extension in the d-coordinates. -/
structure Inputs (γ ρ d H : ℝ) (u : X → ℝ → SliceState L κ ν) (A : ℝ≥0) : Prop
    extends Domain γ ρ d u where
  lip : ∀ v, LipschitzOnWith A (u v) (Icc 0 H)
  plus : ∀ v l, InSpeedBand H .a (fun t => (u v t).1.1 l)
  minus : ∀ v i, InSpeedBand H .d (fun t => (u v t).1.2 i)
  running : ∀ v t, t ∈ Icc (0:ℝ) H →
    (∑ e, runningMass (fun s => max ((u v s).2.1 e) 0) t) ≤ d

def initialCenters (u : X → ℝ → SliceState L κ ν) (v : X) := (u v 0).1.1

namespace Inputs
variable {A₀ : ℝ≥0} (g : Inputs γ ρ d H u A₀)
    (H₀ : ℝ → ℝ) (hφ : IsLeafKernel φ) (hw : 0 < meshWidth 0 N)
    (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (book : X → ℝ → ℝ → CrossingBook (Fin L) κ ν)

def run (n : ℕ) (v : X) : MeshRun (Fin L) κ ν N n H :=
  let w := meshWidth 0 N
  let Z := initialCenters u v
  ⟨aBand (u v) (g.lip v) (g.plus v) hφ hw,
    dBand (u v) (g.lip v) (g.minus v) hφ hw,
    kBand (u v) (g.lip v) Y hφ hw, book v,
    fun t => sliceProfile γ H₀ φ w Z Y S t (u v t),
    fun t => (u v t).2.2,activeSpeed γ H₀ φ w (initialCenters u) Y S τ u v,
    fun t => sliceMass H₀ w Z S t (u v t),
    fun t => sliceField γ H₀ w Z S t (u v t),0,0,0⟩

include g in
theorem centers : Continuous (initialCenters u) :=
  (g.joint.comp' (f := fun v => (v,(0:ℝ))) (by fun_prop)).fst.fst
variable (hr : Constants γ ρ d C K D V δ a b) (hg : 1 < γ) (hc : IsCutProfile H₀)

include hr hg hc in
theorem profiles (n : ℕ) : Profiles γ (g.run H₀ hφ hw Y S τ book n) := by
  have hmass (e) : Continuous (fun z : X × ℝ => max ((u z.1 z.2).2.1 e) 0) :=
    ((balanceCLM e).continuous.comp g.joint).max continuous_const
  exact ⟨⟨fun l => (aCenterCLM l).continuous.comp g.joint,
      fun l => hmass (la l),fun _ _ => rfl⟩,
    ⟨fun i => (dCenterCLM i).continuous.comp g.joint,
      fun i => hmass (ld i),fun _ _ => rfl⟩,
    ⟨fun _ => continuous_const,fun i => hmass (lk i),fun _ _ => rfl⟩,
    g.toDomain.reconstruct hr.toSpeedRange hg hc hφ hw g.centers Y S⟩

theorem total (n : ℕ) (v : X) (ht : t ∈ Icc (0:ℝ) H) :
    let F := g.run H₀ hφ hw Y S τ book n v
    bandsMass F.a F.d F.k t ≤ d := by
  have h := g.running v t ht
  simp only [Fintype.sum_sum_type] at h
  exact h

end Inputs
end RateMap
end Glass.Reverse12.Weighted

