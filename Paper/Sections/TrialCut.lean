import Paper.Sections.AllocatedMass
import Paper.Sections.CutMeasurable
import Paper.Sections.GapOrder

/-! Combine the absolute row cost, bootstrap and actual initial spacings. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass.TrialBand

def CutBounds {ι : Type} [Fintype ι] [DecidableEq ι] {H : ℝ}
    (γ C V w : ℝ) (H₀ : ℝ → ℝ) (a : TrialBand ι .a H) : Prop :=
    let p := cutArray H₀ w (orderFreeGap (fun i => a.X i 0))
    let m := fun t i => a.m i t
    IntegrableOn (cutSpeedSum γ p m) (Ioo 0 H) ∧
    (∫ t in Ioo 0 H, cutSpeedSum γ p m t) ≤ C*V^3 ∧
    IntegrableOn (cutGapSum γ p m) (Ioo 0 H) ∧
    (∫ t in Ioo 0 H, cutGapSum γ p m t) ≤ C*√w*V^3

def cutCoeff {γ : ℝ} {H₀ : ℝ → ℝ} (hg : 1 < γ) (hc : IsCutProfile H₀) :=
  Classical.choose (cut_bound hg hc)

theorem cutCoeff_pos {γ : ℝ} {H₀ : ℝ → ℝ} (hg : 1 < γ) (hc : IsCutProfile H₀) :
    0 < cutCoeff hg hc := (Classical.choose_spec (cut_bound hg hc)).1

theorem cut_of_rows {γ : ℝ} {H₀ : ℝ → ℝ} (hg : 1 < γ) (hc : IsCutProfile H₀)
    {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
      {H V h A w : ℝ} (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
      (hH : 0 ≤ H) (hw : 0 < w) (hv : 2*V ≤ 1) {fa : ι → ℝ → ℝ → ℝ} {fd : κ → ℝ → ℝ → ℝ}
    {fk : ν → ℝ → ℝ → ℝ}
    (ha : a.Balances (fun l s => ∫ x, fa l s x))
    (hd : d.Balances (fun l s => ∫ x, fd l s x))
    (hk : k.Balances (fun l s => ∫ x, fk l s x))
    (hV : 0 < V) (hh : 0 < h) (hA : 0 ≤ A) (hsmall : 24*spendCoeff h A*V < 1)
    (h₀ : a.total 0 + d.total 0 + k.total 0 ≤ V)
    (hal : ∀ t ∈ Icc 0 H, a.total t + d.total t + k.total t ≤ 2*V →
      ∀ᵐ s ∂volume.restrict (Icc 0 t), (∀ l, Integrable (fa l s)) ∧
        (∀ l, Integrable (fd l s)) ∧ (∀ l, Integrable (fk l s)) ∧
        ∀ᵐ x, LocalAllocation h A (a.labelDensity s x) (d.labelDensity s x) (k.labelDensity s x)
          (Sum.elim (Sum.elim (fun l => fa l s x) (fun l => fd l s x)) (fun l => fk l s x))) :
    a.total H + d.total H + k.total H ≤ V + 24*spendCoeff h A*V^2 ∧
      CutBounds γ (cutCoeff hg hc) V w H₀ a := by
  have hcut := (Classical.choose_spec (cut_bound hg hc)).2
  have ht : H ∈ Icc 0 H := right_mem_Icc.mpr hH
  have hm := trial_mass_of_rows a d k (fa := fa) (fd := fd) (fk := fk)
    ha hd hk hV hh hA hsmall h₀ hal H ht
  have h₂ : a.total H ≤ 2*V := by
    linarith only [hm,d.nonneg_total ht,k.nonneg_total ht,mul_lt_mul_of_pos_right hsmall hV]
  exact ⟨hm,hcut w hw V H hv hH (orderFreeGap (fun i => a.X i 0)) a h₂⟩

end Glass.TrialBand

