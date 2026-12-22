import LocalFive12
import MarkBudget12
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {γ ε D C B L R c b H : ℝ} {K : Set Point} {n : ℕ}
  {d : TrainData n c b} {f : Profile} {U W V : Path} {Y : ℝ → ℝ}
  {s : Fin n → ℝ} {M : Fin n → ℝ → ℝ}
  {F : ℕ → Path} {X : ℕ → ℝ → ℝ} {k : ℕ → ℕ}

/-- At a common fixed point the launch offsets agree with the marker update.
The gain record belongs to the actual selected trajectory. -/
theorem record_at_offset (Hbox : Box γ D ε K) (hk : IsCompact K)
    (hB : 0 < B) (hC : 0 < C) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ 1/1024)
    (hbc : b ≤ c) (hc : c ≤ 1) (hn : 0 < n)
    (hr : R = scale C D L B)
    (hf : Near 1 (reference γ) (c*b) f)
    (h₁ : (8+B)*b ≤ 1/2) (h₂ : Passage.otherScale L B C*√c*b ≤ 1/2)
    (hε : (D+1)*(2*((8+B)*b)) ≤ D*ε) (hsmall : 2*((8+B)*b) ≤ 1/2)
    (hvis : 2*(D+1)*((8+B)*b+8*C*((8+B)*b)^2) ≤ 1/16)
    (hclose : ClosingBand γ D b (R*√c*b))
    (hw : Admissible γ 6 8 W) (hi : TimeContinuous 6 8 W)
    (he : ∀ t ∈ Icc (0:ℝ) 8, SliceEq 4 (U t) (W t))
    (h₀ : SliceEq 4 (U 0) (fun x => New12.train γ b d.w d.z f (x-3)))
    (hY : MainMotion γ b (R*√c*b) Y) (hstart : Y 0 = 0)
    (hrep : ∀ t ∈ Icc (0:ℝ) 2, SliceEq 6 (V t) (W t))
    (hmark : Markers b (Launch12.edges n) Y (profileField γ V) s M)
    (hoff : ∀ i, d.z i = -M i 0)
    (hbound : ∀ t ∈ Icc (0:ℝ) (4/3), ∀ᵐ y, |profileField γ V t y| ≤ H)
    (hk' : StrictMono k)
    (hpass : ∀ m, Nonempty (Passage d K γ ((R*√c*b)*mesh m) ε C L
      (B*initialSize (reference γ) f) (mesh m/2) (R*√c*b) m (F m) (X m)))
    (hx : TendstoUniformlyOn (fun j t => X (k j) t-3) Y atTop (Icc (0:ℝ) 2))
    (hlim : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 8, l1 6 (F (k j) t) (W t) < ζ) :
    Trains.Records γ (Passage.recordScale γ L B C R) c b d.w
      (Trains.sal γ (fun x => U 6 (x+3)) - Trains.sal γ f) := by
  have hc₀ := hb.trans_le hbc
  have hv : 0 ≤ B*initialSize (reference γ) f := mul_nonneg hB.le ENNReal.toReal_nonneg
  have hv' : B*initialSize (reference γ) f ≤ B*(c*b) :=
    mul_le_mul_of_nonneg_left (exact_initial_size (by positivity) hf).2.1 hB.le
  have hmass (m : ℕ) (a : Passage d K γ ((R*√c*b)*mesh m) ε C L
      (B*initialSize (reference γ) f) (mesh m/2) (R*√c*b) m (F m) (X m)) :=
    a.marking_budget Hbox hB hC hL hb hbc hc hv hv' (by rw [← hr]) hε hsmall hvis
  have hloc := eventual_local Hbox hk hw
    (fun t ht => (hi t ⟨ht.1,ht.2.trans (by norm_num)⟩).1) hb hb' hclose
    hY hstart hrep hmark hoff hbound hk' hpass hlim hx hmass
  exact Passage.records Hbox.gas hk hB.le hL.le hb hbc hc hv' rfl h₁ h₂ hn hw
    (fun t ht => (hi t ht).1) he h₀ hk' hlim hloc
end Glass.TrainMesh12
