import MotionParam12
import Next.PrefixMean

/-! At fixed centres and masses only the anchor varies. All bounds here are independent of the mesh. -/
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
    {H γ V T w s t x h : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap
open LeafTable Metric
open scoped NNReal


variable {a b δ : ℝ}


variable {X : Type} [TopologicalSpace X]
    {G : X → MeshRun (Fin L) κ ν N n H} {ι : Type} {i : SpeedBand}
    {A : X → TrialBand ι i H}



variable {ρ d C K D : ℝ} {u : X → ℝ → SliceState L κ ν}
    {Y : ν → ℝ} {Z₀ : X → Fin L → ℝ}


def anchorAt (v : SliceState L κ ν) (A : GasMatrix) : SliceState L κ ν := (v.1,v.2.1,A)

section Anchor
variable (hr : SpeedRange γ ρ d C K D)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (hw : 0 < w)
    (Z : Fin L → ℝ) (Y : ν → ℝ) (S : Finset κ) (t : ℝ)
    (v : SliceState L κ ν) (hv : positiveTotal v.2.1 ≤ d)
    {A B : GasMatrix} (ha : A ∈ closedBall (stateMatrix γ (reference γ)) ρ)
    (hb : B ∈ closedBall (stateMatrix γ (reference γ)) ρ)

include hr hc hφ hw hv ha hb

theorem anchor_matrix (x : ℝ) :
    ‖stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t (anchorAt v A) x) -
      stateMatrix γ (sliceProfile γ H₀ φ w Z Y S t (anchorAt v B) x)‖ ≤ 2 * ‖A-B‖ := by
  obtain ⟨hR,hi,hδ,hu⟩ := hr.estimates hc hφ hw Z Y S t (anchorAt v A) d hv le_rfl ha
  have hu' := (hr.estimates hc hφ hw Z Y S t (anchorAt v B) d hv le_rfl hb).2.2.2
  have h := hu.stable hu' hR hR hi hi hδ x
  have he : sliceR γ H₀ φ w Z Y S t (anchorAt v B) =
      sliceR γ H₀ φ w Z Y S t (anchorAt v A) := rfl
  rw [he] at h
  simp only [sub_self,norm_zero,integral_zero,mul_zero,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (toTri_norm_sub_le A B) zero_le_two)

variable (hg : 1 < γ)
include hg

theorem anchor_speed (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x m e : ℝ)
    (hm : |m| ≤ d) (he : |e| ≤ d) :
    |sliceSpeed γ H₀ φ w Z Y S t (anchorAt v A) σ x m e -
      sliceSpeed γ H₀ φ w Z Y S t (anchorAt v B) σ x m e| ≤ D * (K * (2 * ‖A-B‖)) := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨h₁,h₂⟩ := hr.physical_near hp hc hφ hw Z Y S t (anchorAt v A) hv ha x
  obtain ⟨h₃,h₄⟩ := hr.physical_near hp hc hφ hw Z Y S t (anchorAt v B) hv hb x
  have h := hr.lip σ hs _ _ m m e e h₂ h₄ hm hm he he
  simp only [sub_self,abs_zero,add_zero] at h
  have h' := hr.inverse _ _ h₁ h₃
    (hr.matrix_near hc hφ hw Z Y S t (anchorAt v A) hv le_rfl ha x)
    (hr.matrix_near hc hφ hw Z Y S t (anchorAt v B) hv le_rfl hb x)
  exact h.trans (mul_le_mul_of_nonneg_left
    (h'.trans (mul_le_mul_of_nonneg_left (anchor_matrix hr hc hφ hw Z Y S t v hv ha hb x)
      hr.pos.le)) hr.lip_pos.le)

theorem anchor_velocity (τ : κ → ℝ) (a : ℝ) (P : CutPattern L)
    (i : Labels (Fin L) κ ν) :
    |sliceVelocity γ H₀ φ w Z Y S τ a P t (anchorAt v A) i -
      sliceVelocity γ H₀ φ w Z Y S τ a P t (anchorAt v B) i| ≤ D * (K * (2 * ‖A-B‖)) := by
  have hz : |(0:ℝ)| ≤ d := by simpa using hr.mass.le
  have hn : 0 ≤ D * (K * (2 * ‖A-B‖)) :=
    mul_nonneg hr.lip_pos.le (mul_nonneg hr.pos.le (by positivity))
  have hs := anchor_speed hr hc hφ hw Z Y S t v hv ha hb hg
  rcases i with (l|i)|k
  · exact hs 1 (Or.inr rfl) (LeafTable.leftEdge w P v.1.1 l)
      (blockMass P (fun j => v.2.1 (la j)) l) (priorCost γ H₀ φ w Z Y S P t v l)
      ((blockMass_le_total P v l).trans hv)
      ((slice_correction_bound hg hc hφ hw Z Y S t v _).trans hv)
  · simp only [sliceVelocity,Sum.elim_inl,Sum.elim_inr,rightVelocity]
    split
    · exact hs (-1) (Or.inl rfl) (v.1.2 i - w^5) (max (v.2.1 (ld i)) 0) 0
        (by rw [abs_of_nonneg (le_max_right _ _)]; exact (balance_le_total _ _).trans hv) hz
    split
    · simpa using hn
    exact hs (-1) (Or.inl rfl) (v.1.2 i) 0 0 hz hz
  · exact (show |(0:ℝ)-0| ≤ _ by simpa using hn)

end Anchor


end RateMap
end Glass.Reverse12.Weighted

