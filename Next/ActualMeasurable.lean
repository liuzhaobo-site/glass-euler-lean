import Next.ActualLaws
import Next.TracePairs
import Next.PlanMeasurable
import Next.ReadMeasurable

/-! §§7.3,8.4. Joint measurability of the actual book on the time-space plane.
No assumption on the state path outside the slab. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {H γ c b : ℝ} {N n : ℕ} {H₀ φ : ℝ → ℝ} {σ : Order H N n}
    {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)} {hN : 0 < N}
    {u : Branch c b σ → ℝ → EState H N n}

variable {r δ C K D M B : ℝ}

theorem Solves.actual_measurable
    {A : MatrixField c b σ} (h : Solves γ H₀ hw A u)
    (hr : SpeedRange γ r δ C K D) (hH : 0 < H) (hg : 1 < γ)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hN : 0 < N)
    (hB : B ≤ δ)
    (hm : ∀ p t, t ∈ Icc 0 H → u p t ∈ massRegion γ M B r H N n)
    (p : Branch c b σ) (ha : AcousticPaths H N n (u p)) :
    MeasurableRows (orbitBook hH H₀ hw (actualBook γ H₀ φ c b σ hN) u p) := by
  let v := clippedState hH.le (u p)
  obtain ⟨hv,hl,hs⟩ := clippedState_spec hH.le (h.lip p).choose_spec ha
  have h₀ : (v 0).1.1 = leftStart σ p := by
    unfold v
    rw [clippedState_eq hH.le _ (left_mem_Icc.mpr hH.le),h.initial]
    rfl
  let U := extendedPath hH.le (gasPath γ H₀ φ (u p))
  have hU (t) (ht : t ∈ Icc 0 H) : U t = gasPath γ H₀ φ v t := by
    unfold U v
    rw [extendedPath_eq hH.le _ ht,gasPath,gasPath,
      clippedState_eq hH.le _ (left_mem_Icc.mpr hH.le),clippedState_eq hH.le _ ht]
  have hb (t) : v t ∈ massRegion γ M B r H N n := hm p _ (slabTime hH.le t).property
  let P := orbitBook hH H₀ hw (actualBook γ H₀ φ c b σ hN) u p
  let F := assemble γ H₀ hl hs hφ hw.1 P U
  have ho : F.Observables γ :=
    assembled_observables γ H₀ hl hs hφ hw.1 P U hg hc hv
      (extendedPath_measurable hH.le _ ((h.gas_continuous hr.toSliceRange hg hc hφ hB hm).2 p))
  apply orbit_on_slab (f := actualPairs γ H₀ φ c b σ) hH hc hw hN u p
  intro j y d
  let G := withTraceSpeed F γ H₀ φ (leftStart σ p) j v
  have hg' : G.Observables γ :=
    withTraceSpeed_observables ho hr hg hc hφ hw.1 (leftStart σ p) j hv
      (fun t => le_trans (hb t).2.1 hB) (fun t => (hb t).2.2)
  refine ⟨fun t x => readPairs γ H₀ G t x σ j y d,?_,readPairs_measurable hg hc hg' σ j y d⟩
  intro t ht x
  have ht' := trace_pairs_eq hl hs hφ hw.1 γ H₀ P U p j y d t x h₀ (hU t ht)
  dsimp only at ht'
  rw [clippedState_eq hH.le (u p) ht] at ht'
  exact ht'

end Glass.LeafTable
