import CutParam12
import Next.VelocityTrace
import Next.CellMeasurable
import Next.StateBands

/-! Actual signed trial paths. The launch test is made at time t,
and the correction uses the truncated union of all envelopes even
on a trial where the paths have crossed. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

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

/-- Coordinates supplied by a compact trial box. -/
structure Domain (γ ρ d : ℝ) (u : X → ℝ → SliceState L κ ν) : Prop where
  joint : Continuous (Function.uncurry u)
  small : ∀ v t, positiveTotal (u v t).2.1 ≤ d
  anchor : ∀ v t, (u v t).2.2 ∈ closedBall (stateMatrix γ (reference γ)) ρ

def activeSpeed (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ)
    (Z₀ : X → Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (u : X → ℝ → SliceState L κ ν) (v : X) (t : ℝ) :=
  sliceVelocity γ H₀ φ w (Z₀ v) Y S τ t (pattern H₀ w (Z₀ v) t) t (u v t)

namespace Domain
variable (g : Domain γ ρ d u) (hr : SpeedRange γ ρ d C K D)
  (hg : 1 < γ) (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
include g hr hg hc hφ hw

theorem reconstruct (hz : Continuous Z₀) (Y : ν → ℝ) (S : Finset κ) :
    Continuous (fun z : X × ℝ × ℝ => stateMatrix γ
      (sliceProfile γ H₀ φ w (Z₀ z.1) Y S z.2.1 (u z.1 z.2.1) z.2.2)) := by
  have hu : Continuous (fun z : X × ℝ × ℝ => u z.1 z.2.1) :=
    g.joint.comp' (f := fun z : X × ℝ × ℝ => (z.1,z.2.1)) (by fun_prop)
  have hj : Continuous (fun z : X × ℝ × ℝ => ((Z₀ z.1,z.2.1,u z.1 z.2.1),z.2.2)) :=
    ((hz.comp continuous_fst).prodMk (continuous_snd.fst.prodMk hu)).prodMk continuous_snd.snd
  have h := (hr.matrix_continuousOn (L := L) hg hc hφ hw Y S le_rfl).comp_continuous
    (f := fun z : X × ℝ × ℝ => ((Z₀ z.1,z.2.1,u z.1 z.2.1),z.2.2)) hj
    (fun z => ⟨⟨g.small z.1 z.2.1,g.anchor z.1 z.2.1⟩,mem_univ _⟩)
  exact h

theorem velocity (hz : Continuous Z₀) (Y : ν → ℝ) (S : Finset κ)
    (τ : κ → ℝ) (v : X) (e : Labels (Fin L) κ ν) :
    ∀ᵐ z ∂plane, ContinuousAt (fun b => activeSpeed γ H₀ φ w Z₀ Y S τ u b z.1 e) v := by
  filter_upwards [stable_profile_ae hc hw hz v] with z h
  let P := pattern H₀ w (Z₀ v) z.1
  have hu : Continuous (fun b => u b z.1) :=
    g.joint.comp' (f := fun b => (b,z.1)) (by fun_prop)
  have ht := (hr.velocity_continuousOn hg hc hφ hw Y S τ z.1 P e).comp_continuous
    (hu.prodMk (hz.prodMk (continuous_const (y := z.1))))
    (fun b => ⟨⟨g.small b z.1,g.anchor b z.1⟩,mem_univ _⟩)
  apply ht.continuousAt.congr
  filter_upwards [h] with b hb
  have hp : pattern H₀ w (Z₀ b) z.1 = P := funext fun i => funext fun j => propext (hb i j)
  unfold activeSpeed
  rw [hp]
  rfl

theorem measurable (Z₀ : X → Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ)
    (τ : κ → ℝ) (v : X) (e : Labels (Fin L) κ ν) :
    Measurable (fun t => activeSpeed γ H₀ φ w Z₀ Y S τ u v t e) := by
  let P := pattern H₀ w (Z₀ v)
  let f := fun (p : CutPattern L) (a t : ℝ) =>
    sliceVelocity γ H₀ φ w (Z₀ v) Y S τ a p t (u v t) e
  have hu : Continuous (u v) := g.joint.comp' (f := fun t => (v,t)) (by fun_prop)
  have h (p : CutPattern L) (a : ℝ) : Measurable (f p a) :=
    (hr.velocity_trace hg hc hφ hw (Z₀ v) Y S τ a p (u v) hu (g.small v) (g.anchor v) e).measurable
  have he (p : CutPattern L) : Measurable (fun t => f p t t) := by
    unfold f at *
    rcases e with (l|i)|k
    · exact h p 0
    · by_cases hi : i ∈ S
      · specialize h p 0
        simp only [sliceVelocity,Sum.elim_inr,Sum.elim_inl,rightVelocity,ite_eq_left hi] at h ⊢
        exact h
      specialize h p (τ i)
      simp only [sliceVelocity,Sum.elim_inr,Sum.elim_inl,rightVelocity,ite_eq_right hi,
        lt_self_iff_false,ite_false] at h ⊢
      exact Measurable.ite measurableSet_Iio measurable_const h
    · exact measurable_const
  intro s hs
  change MeasurableSet {t | f (P t) t t ∈ s}
  have eq : {t | f (P t) t t ∈ s} =
      ⋃ p : CutPattern L, {t | P t = p} ∩ {t | f p t t ∈ s} := by
    ext t
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun p => (measurableSet_pattern hc w (Z₀ v) p).inter (he p hs)

end Domain

end RateMap
end Glass.Reverse12.Weighted

