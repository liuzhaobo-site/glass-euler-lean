import Paper.Sections.Speed

/-! Use §8.1 to retain speed 3/2 for the lower bound in §9.2. -/
noncomputable section
open Set MeasureTheory Real
open scoped NNReal
namespace Glass
variable {X Y : ℝ → ℝ} {H s t c w x ε : ℝ} {K L : ℝ≥0}

def AcousticBand (H ε : ℝ) (X : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ v : ℝ, |v+ε| < 1/2 ∧ HasDerivAt X v t

theorem acoustic_secants (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H ε X)
    (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
    (-ε-1/2)*(t-s) ≤ X t-X s ∧ X t-X s ≤ (-ε+1/2)*(t-s) := by
  have hl : LipschitzOnWith 0 (fun _ : ℝ => (0:ℝ)) (Icc 0 H) :=
    (LipschitzWith.const _).lipschitzOnWith
  have h₁ : (-ε-1/2)*(t-s) ≤ (X t-0) - (X s-0) := by
    refine secant_of_ae_speed hx hl ?_ s hs t ht hst
    filter_upwards [hv] with z hz
    obtain ⟨v,hh,hd⟩ := hz
    exact ⟨_,_,hd,hasDerivAt_const z 0,by linarith [(abs_lt.mp hh).1]⟩
  have h₂ : (ε-1/2)*(t-s) ≤ (0-X t) - (0-X s) := by
    refine secant_of_ae_speed hl hx ?_ s hs t ht hst
    filter_upwards [hv] with z hz
    obtain ⟨v,hh,hd⟩ := hz
    exact ⟨_,_,hasDerivAt_const z 0,hd,by linarith [(abs_lt.mp hh).2]⟩
  constructor <;> linarith

theorem acoustic_relative (hx : AcousticBand H (-1) X) (hy : AcousticBand H 1 Y) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 H), deriv (fun z => X z - Y z) t ≤ 3 := by
  apply ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
  filter_upwards [hx,hy] with t h₁ h₂
  obtain ⟨a,ha,da⟩ := h₁
  obtain ⟨b,hb,db⟩ := h₂
  change deriv (X-Y) t ≤ 3
  rw [(da.sub db).deriv]
  linarith [(abs_lt.mp ha).2,(abs_lt.mp hb).1]

def hitUpdate (X : ℝ → ℝ) (t c : ℝ) := X 0+c-X t

theorem hitUpdate_range (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H (-1) X)
    (hH : 2 ≤ H) (ht : t ∈ Icc 0 H) (hc : c ∈ Icc (-1:ℝ) 2) :
    hitUpdate X t c ∈ Icc (-2*H) (2*H) := by
  have h := acoustic_secants hx hv (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  unfold hitUpdate
  constructor <;> linarith [ht.1,ht.2,h.1,h.2,hc.1,hc.2]

theorem hitUpdate_fixed : hitUpdate X t c = X 0 ↔ X t = c := by
  unfold hitUpdate
  constructor <;> intro h <;> linarith

theorem left_shift (hx : LipschitzOnWith K X (Icc 0 H)) (hv : AcousticBand H (-1) X)
    (hf : hitUpdate X t (c-2*√w) = X 0) (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 H)
    (hts : s-t ∈ Ico 0 w) (hpos : |x-c| ≤ 2*w) :
    |(x-X s)-2*√w| ≤ 7/2*w := by
  have h := acoustic_secants hx hv ht hs (sub_nonneg.mp hts.1)
  rw [hitUpdate_fixed] at hf
  rw [abs_le] at hpos ⊢
  constructor <;> linarith [h.1,h.2,hts.1,hts.2]

end Glass

