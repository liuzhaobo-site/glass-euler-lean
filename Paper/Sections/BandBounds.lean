import Paper.Sections.SolvedCost
import Paper.Sections.GapTranslate

/-! §8.2. Recover the three interactions and the three transverse
estimates from a single bound on total running masses. -/
open MeasureTheory Set
open scoped NNReal
namespace Glass.TrialBand
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {j : SpeedBand} {H : ℝ}

def Transverse (F : TrialBand ι j H) (V : ℝ) : Prop :=
  ∀ {i : SpeedBand}, i ≠ j → ∀ {L : ℝ≥0} {Y : ℝ → ℝ},
    LipschitzOnWith L Y (Icc 0 H) → InSpeedBand H i Y →
      (∫ t in Icc 0 H, bandDensity F.X F.m F.φ t (Y t)) ≤ 4*V

theorem transverse_of_total (F : TrialBand ι j H) {V : ℝ}
    (hH : 0 ≤ H) (hf : F.total H ≤ 2*V) : F.Transverse V := by
  intro i hne L Y hy hs
  simpa only [add_zero] using F.translate_bound hne hH hy hs hf 0

variable (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)

structure BandBounds (V : ℝ) : Prop where
  ta : a.total H ≤ 2*V
  td : d.total H ≤ 2*V
  tk : k.total H ≤ 2*V
  ad : a.cross d H ≤ 8*V^2
  ak : a.cross k H ≤ 8*V^2
  kd : k.cross d H ≤ 8*V^2
  ya : a.Transverse V
  yd : d.Transverse V
  yk : k.Transverse V

theorem band_bounds {C V : ℝ} (hH : 0 ≤ H) (hV : 0 < V) (hs : C*V < 1)
    (hm : a.total H + d.total H + k.total H ≤ V + C*V^2) :
    BandBounds a d k V := by
  have ht := right_mem_Icc.mpr hH
  have hb : a.total H + d.total H + k.total H ≤ 2*V := by
    linarith only [hm,mul_lt_mul_of_pos_right hs hV]
  have ha := a.nonneg_total ht
  have hd := d.nonneg_total ht
  have hk := k.nonneg_total ht
  have ta : a.total H ≤ 2*V := by linarith only [hb,hd,hk]
  have td : d.total H ≤ 2*V := by linarith only [hb,ha,hk]
  have tk : k.total H ≤ 2*V := by linarith only [hb,ha,hd]
  exact ⟨ta,td,tk,a.cross_bound d (fun h => by cases h) ht ta td,
    a.cross_bound k (fun h => by cases h) ht ta tk,k.cross_bound d (fun h => by cases h) ht tk td,
    a.transverse_of_total hH ta,d.transverse_of_total hH td,k.transverse_of_total hH tk⟩

end Glass.TrialBand
