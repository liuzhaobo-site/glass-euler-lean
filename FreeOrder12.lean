import MeanSolve12
import PrimitiveParam12
import Next.SwapVelocity
import Next.SwapContext

noncomputable section
open Set MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x B : ℝ} {L N n : ℕ} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}




namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}



namespace Rank
variable {E : Type} [TopologicalSpace E]

abbrev Chart (L : ℕ) := Equiv.Perm (Fin L)

def starts (Z : X → Fin L → ℝ) (σ : Chart L) (v : X) := Z v ∘ σ
def branch (u : X → ℝ → SliceState L κ ν) (σ : Chart L) (v : X) (t : ℝ) :=
  swapState σ (u v t)
def sector (Z : X → Fin L → ℝ) (σ : Chart L) := {v | Monotone (starts Z σ v)}
omit [TopologicalSpace X] in
theorem mem (Z : X → Fin L → ℝ) (v : X) : v ∈ sector Z (Tuple.sort (Z v)) :=
  Tuple.monotone_sort (Z v)
theorem cont (hz : Continuous Z₀) (σ : Chart L) : Continuous (starts Z₀ σ) :=
  continuous_pi fun i => (continuous_apply (σ i)).comp hz
theorem closed (hz : Continuous Z₀) (σ : Chart L) : IsClosed (sector Z₀ σ) :=
  isClosed_monotone.preimage (cont hz σ)

theorem glue (hz : Continuous Z₀) {g : Chart L → X → E} {v : X}
    (hc : ∀ σ, ContinuousAt (g σ) v)
    (he : ∀ σ π, v ∈ sector Z₀ σ → v ∈ sector Z₀ π → g π v = g σ v) :
    ContinuousAt (fun y => g (Tuple.sort (Z₀ y)) y) v := by
  rw [ContinuousAt,tendsto_def]
  intro U hU
  have h (σ : Chart L) : ∀ᶠ y in 𝓝 v, y ∈ sector Z₀ σ → g σ y ∈ U := by
    by_cases hs : v ∈ sector Z₀ σ
    · have hi : U ∈ 𝓝 (g σ v) := by rw [he _ σ (mem _ _) hs]; exact hU
      filter_upwards [(hc σ).preimage_mem_nhds hi] with y hy
      exact fun _ => hy
    · filter_upwards [(closed hz σ).isOpen_compl.mem_nhds hs] with y hy
      exact fun hy' => (hy hy').elim
  filter_upwards [eventually_all.mpr h] with y hy
  exact hy _ (mem _ _)

variable {σ π : Chart L} {v : X}
def between (σ π : Chart L) := π.trans σ.symm

theorem starts_between (Z : Fin L → ℝ) (σ π : Chart L) :
    Z ∘ π = (Z ∘ σ) ∘ between σ π := by
  funext i
  simp [between]

omit [TopologicalSpace X] in
theorem weights (h : v ∈ sector Z₀ σ) (k : v ∈ sector Z₀ π) (H₀ : ℝ → ℝ)
    (w t : ℝ) (i j : Fin L) :
    groupWeight H₀ w ((Z₀ v ∘ σ) ∘ between σ π) t i j =
      groupWeight H₀ w (Z₀ v ∘ σ) t (between σ π i) (between σ π j) := by
  rw [← starts_between]
  exact tie_groupWeight (Z₀ v) σ π h k H₀ w t i j

omit [Fintype κ] [Fintype ν] in
theorem state_between (a : SliceState L κ ν) (σ π : Chart L) :
    swapState π a = swapState (between σ π) (swapState σ a) := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (Prod.ext (funext fun l => ?_) rfl)
  · simp [between]
  · rcases l with (i|j)|r
    · change a.2.1 (la (π i)) = a.2.1 (la (σ (σ.symm (π i))))
      rw [Equiv.apply_symm_apply]
    · rfl
    · rfl

omit [Fintype κ] [Fintype ν] in
theorem label_between (e : Labels (Fin L) κ ν) (σ π : Chart L) :
    swapLabel κ ν (between σ π) ((swapLabel κ ν π).symm e) =
      (swapLabel κ ν σ).symm e := by
  rcases e with (i|j)|r
  · change la (σ.symm (π (π.symm i))) = la (σ.symm i)
    rw [Equiv.apply_symm_apply]
  · rfl
  · rfl


variable (γ : ℝ) (H₀ φ : ℝ → ℝ) (w : ℝ) (Y : ν → ℝ) (S : Finset κ) (τ : κ → ℝ)
    (u : X → ℝ → SliceState L κ ν)

omit [TopologicalSpace X] in
theorem speed_tie (t : ℝ) (e : Labels (Fin L) κ ν)
    (h : v ∈ sector Z₀ σ) (k : v ∈ sector Z₀ π) :
    activeSpeed γ H₀ φ w (starts Z₀ π) Y S τ (branch u π) v t ((swapLabel κ ν π).symm e) =
    activeSpeed γ H₀ φ w (starts Z₀ σ) Y S τ (branch u σ) v t ((swapLabel κ ν σ).symm e) := by
  have hp := weights h k H₀ w t
  unfold activeSpeed starts branch
  rw [starts_between (Z₀ v) σ π,state_between _ σ π,
    swap_pattern (Z := Z₀ v ∘ σ) (π := between σ π) hp,
    swap_velocity γ H₀ φ w (Z₀ v ∘ σ) Y S t _ (between σ π) hp,label_between]

omit [TopologicalSpace X] in
theorem flux_tie (t : ℝ) (A : GasMatrix)
    (h : v ∈ sector Z₀ σ) (k : v ∈ sector Z₀ π) :
    meanRHS γ H₀ φ w (starts Z₀ π) Y S τ (branch u π) v t A =
    meanRHS γ H₀ φ w (starts Z₀ σ) Y S τ (branch u σ) v t A := by
  have hp := weights h k H₀ w t
  unfold meanRHS starts branch
  rw [starts_between (Z₀ v) σ π,state_between _ σ π,
    swap_pattern (Z := Z₀ v ∘ σ) (π := between σ π) hp]
  exact swap_flux γ H₀ φ w (Z₀ v ∘ σ) Y S t
    (anchorAt (swapState σ (u v t)) A) (between σ π) hp τ t _

omit [TopologicalSpace X] in
theorem total (σ : Chart L) (v : X) (t : ℝ) :
    positiveTotal (branch u σ v t).2.1 = positiveTotal (u v t).2.1 :=
  Equiv.sum_comp (swapLabel κ ν σ) (fun e => max ((u v t).2.1 e) 0)
omit [Fintype κ] [Fintype ν] in
theorem joint (hu : Continuous (Function.uncurry u)) (σ : Chart L) :
    Continuous (Function.uncurry (branch u σ)) := (continuous_swapState σ).comp hu

theorem domain (g : Domain γ ρ d u) (σ : Chart L) : Domain γ ρ d (branch u σ) :=
  ⟨joint u g.joint σ,fun v t => (total u σ v t).trans_le (g.small v t),g.anchor⟩
end Rank


end RateMap
end Glass.Reverse12.Weighted

