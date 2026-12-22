import Paper.Defs.Gas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Glass

abbrev State := EuclideanSpace ℝ (Fin 3)
abbrev Profile := ℝ → State
abbrev Path := ℝ → Profile
abbrev Test := ℝ × ℝ → ℝ

def triple (x y z : ℝ) : State := !₂[x, y, z]
def pressure (γ : ℝ) (u : State) : ℝ := (γ - 1) / u 0 * (u 2 - u 1 ^ 2 / 2)
def flux (γ : ℝ) (u : State) := triple (-u 1) (pressure γ u) (pressure γ u * u 1)
def primitive (γ : ℝ) (u : State) := triple (u 0) (u 1) (pressure γ u)
def conserved (γ : ℝ) (w : State) := triple (w 0) (w 1) (w 2 * w 0 / (γ-1) + w 1 ^ 2 / 2)
def Physical (γ : ℝ) (u : State) : Prop := 0 < u 0 ∧ 0 < pressure γ u
def PhysicalW (w : State) : Prop := 0 < w 0 ∧ 0 < w 2
def entropyW (γ : ℝ) (w : State) := Real.log (w 2 * w 0 ^ γ)
def entropy (γ : ℝ) (u : State) := entropyW γ (primitive γ u)

theorem pressure_conserved {γ : ℝ} (hg : 1 < γ) {w : State} (h : 0 < w 0) :
    pressure γ (conserved γ w) = w 2 := by
  change (γ - 1) / w 0 * (w 2 * w 0 / (γ-1) + w 1 ^ 2 / 2 - w 1 ^ 2 / 2) = w 2
  rw [add_sub_cancel_right]
  have hn : 0 < γ - 1 := by linarith
  field_simp

theorem primitive_conserved {γ : ℝ} (hg : 1 < γ) {w : State} (h : 0 < w 0) :
    primitive γ (conserved γ w) = w := by
  unfold primitive
  rw [pressure_conserved hg h]
  ext i
  fin_cases i <;> rfl

theorem entropy_conserved {γ : ℝ} (hg : 1 < γ) {w : State} (h : 0 < w 0) :
    entropy γ (conserved γ w) = entropyW γ w := by
  rw [entropy, primitive_conserved hg h]

def dx (L : ℝ) : Measure ℝ := volume.restrict (Ioo 0 L)
def strip (L T : ℝ) := Ioo 0 T ×ˢ Ioo 0 L
def SliceEq (L : ℝ) (f g : Profile) : Prop := f =ᵐ[dx L] g
def const (u : State) : Profile := fun _ => u

/-- Essential variation, ignoring changes on spatial null sets. -/
def tv (L : ℝ) (f : Profile) : ℝ≥0∞ :=
  ⨅ g : {g : Profile // SliceEq L f g}, eVariationOn g.val (Ioo 0 L)

def Near (L : ℝ) (p : State) (r : ℝ) (f : Profile) : Prop :=
  Integrable f (dx L) ∧ eLpNorm (fun x => f x - p) ∞ (dx L) + tv L f ≤ ENNReal.ofReal r

def l1 (L : ℝ) (f g : Profile) : ℝ := ∫ x, ‖f x - g x‖ ∂dx L

def TimeContinuous (L T : ℝ) (U : Path) : Prop :=
  ∀ s ∈ Icc 0 T, Integrable (U s) (dx L) ∧
    Tendsto (fun t => l1 L (U t) (U s)) (𝓝[Icc 0 T] s) (𝓝 0)

def TimeLip (L T : ℝ) (U : Path) : Prop :=
  (∀ t ∈ Icc 0 T, Integrable (U t) (dx L)) ∧
  ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, l1 L (U t) (U s) ≤ K * |t-s|

def Budget (L T : ℝ) (p : State) (ρ : ℝ) (U : Path) : Prop :=
  TimeContinuous L T U ∧ ∀ t ∈ Icc 0 T, Near L p ρ (U t)

def EntropyPair (γ : ℝ) (E Q : State → ℝ) : Prop :=
  ContDiffOn ℝ ∞ E {u | Physical γ u} ∧ ContDiffOn ℝ ∞ Q {u | Physical γ u} ∧
  ConvexOn ℝ {u | Physical γ u} E ∧
  ∀ u, Physical γ u → fderiv ℝ Q u = (fderiv ℝ E u).comp (fderiv ℝ (flux γ) u)

def IsTest (L T : ℝ) (φ : Test) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ strip L T

def weak (L T : ℝ) (U : Path) (E Q : State → ℝ) (φ : Test) :=
  ∫ z in strip L T, E (U z.1 z.2) * fderiv ℝ φ z (1,0) +
    Q (U z.1 z.2) * fderiv ℝ φ z (0,1)

/-- Strong end traces are included via time continuity in the trajectory specifications. -/
def Admissible (γ L T : ℝ) (U : Path) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × ℝ => U z.1 z.2) (volume.restrict (strip L T)) ∧
  (∃ K : Set State, IsCompact K ∧ K ⊆ {u | Physical γ u} ∧
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, U t x ∈ K) ∧
  (∀ i : Fin 3, ∀ φ, IsTest L T φ →
    weak L T U (fun u => u i) (fun u => flux γ u i) φ = 0) ∧
  ∀ E Q, EntropyPair γ E Q → ∀ φ, IsTest L T φ → (∀ z, 0 ≤ φ z) →
    0 ≤ weak L T U E Q φ

def Reach (γ L T : ℝ) (p : State) (ρ : ℝ) (f : Profile) (q : State) : Prop :=
  0 < T ∧ Physical γ q ∧ ∃ U : Path, Admissible γ L T U ∧ Budget L T p ρ U ∧
    SliceEq L (U 0) f ∧ SliceEq L (U T) (const q)

end Glass
