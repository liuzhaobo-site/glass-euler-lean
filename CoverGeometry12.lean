import GateMiddle12

/-! A centre is either prescribed near midtime, or has a nonzero birth
or payer row in its launch batch. Neither conclusion assumes coverage. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}




def Central (H : ℝ) (X : ℝ → ℝ) := ∃ t ∈ Icc (H/4+16) (3*H/4-16),
    X t ∈ Icc (-1/8:ℝ) (9/8)

theorem hit_central {X : ℝ → ℝ} {z y : ℝ} (hh : 2048 ≤ H) (hz : z ∈ Icc (-1:ℝ) 3)
    (hy : y ∈ Icc (-1/8:ℝ) (9/8)) (hs : X 0 = H/2 + 32*z)
    (hv : ∀ s ∈ Icc (0:ℝ) H, X 0 - X s ∈ Icc (3/4*s) (5/4*s))
    (ht : t ∈ Icc (0:ℝ) H) (he : X t = y) :
    t ∈ Icc (H/4+16) (3*H/4-16) := by
  have h := hv t ht
  constructor <;> linarith only [hs,he,hh,h.1,h.2,hz.1,hz.2,hy.1,hy.2]

theorem central_gate {X : ℝ → ℝ}
    (h : Central H X) (hs : s ∈ Icc (0:ℝ) H)
    (hg : ∀ u ∈ Icc (0:ℝ) H, ∀ v ∈ Icc (0:ℝ) H, u ≤ v →
      (v-u)/2 ≤ X v-X u ∨ (v-u)/2 ≤ X u-X v)
    (hx : x ∈ Ioo (0:ℝ) 1) (hd : |x-X s| ≤ 1) : InGate H s x := by
  obtain ⟨t,ht,hy⟩ := h
  have ht' : t ∈ Icc (0:ℝ) H := by constructor <;> linarith [ht.1,ht.2]
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  refine ⟨by constructor <;> linarith [hx.1,hx.2],?_⟩
  have hh : |s-H/2| ≤ H/4-2 := by
    rcases le_total t s with he|he
    · rcases hg t ht' s hs he with h|h <;>
        exact abs_le.mpr ⟨by linarith [ht.1,ht.2,hy.1,hy.2,hx.1,hx.2],
          by linarith [ht.1,ht.2,hy.1,hy.2,hx.1,hx.2]⟩
    rcases hg s hs t ht' he with h|h <;>
      exact abs_le.mpr ⟨by linarith [ht.1,ht.2,hy.1,hy.2,hx.1,hx.2],
        by linarith [ht.1,ht.2,hy.1,hy.2,hx.1,hx.2]⟩
  linarith only [hh,hx.2]

theorem born_gate {X : ℝ → ℝ} {u : ℝ}
    (h : X u + |u-H/2|/2 + 3*w ≤ H/8) (hw : 0 < w)
    (hx : x ∈ Ioo (0:ℝ) 1) (hd : |x-X s| ≤ w)
    (hs : u ≤ s) (hg : (s-u)/2 ≤ X u-X s) :
    InGate H s x := by
  refine ⟨by constructor <;> linarith [hx.1,hx.2],?_⟩
  have hu := abs_sub_le s u (H/2)
  rw [abs_of_nonneg (sub_nonneg.mpr hs)] at hu
  linarith only [h,hu,hg,(abs_le.mp hd).2,hw]

theorem paid_gate {X : ℝ → ℝ} {u : ℝ}
    (h : X u + |u-H/2|/2 + 3*w ≤ H/8) (hw : 0 < w)
    (hx : x ∈ Ioo (0:ℝ) 1) (hd : |x-X s| ≤ w)
    (hs : s ≤ u+w) (hg : s ≤ u → (u-s)/2 ≤ X u-X s)
    (hf : u ≤ s → X s-X u ≤ 3/2*(s-u)) :
    InGate H s x := by
  refine ⟨by constructor <;> linarith [hx.1,hx.2],?_⟩
  have hu := abs_sub_le s u (H/2)
  rcases le_total s u with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hu
    linarith only [h,hu,hg he,(abs_le.mp hd).2,hw]
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at hu
  linarith only [h,hu,hf he,(abs_le.mp hd).2,hs]

theorem density_near {ι : Type} {i : SpeedBand} {A : TrialBand ι i H}
    {l : ι} (hφ : IsLeafKernel φ) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (hs : A.φ l = leafShape φ (w^5)) (hd : A.labelDensity s x l ≠ 0) :
    |x - A.X l s| ≤ w := by
  have h : w^5 ≤ w := pow_le_of_le_one hw.1.le (hw.2.trans (by norm_num : (1:ℝ)/16 ≤ 1))
    (by decide)
  by_contra! hn
  exact hd (by rw [TrialBand.labelDensity,hs,leafShape_zero hφ (pow_pos hw.1 5)
    (h.trans hn.le),mul_zero])




end RateMap
end Glass.Reverse12.Weighted

