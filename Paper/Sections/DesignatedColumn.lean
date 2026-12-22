import Paper.Sections.AllocationTrial

/-! §9.2. A principal d column uses the instantaneous mass of its own
label. The running mass bound is only used to certify the column. -/
open Set MeasureTheory
open scoped Classical
namespace Glass
variable {κ : Type} [Fintype κ] {γ h H t V : ℝ} {Z : ℝ → GasMatrix}

theorem designated_column (d : TrialBand κ .d H) (ht : t ∈ Icc 0 H)
    (hb : d.total t ≤ 2*V) (hc : ColumnControl γ V h Z) (i : κ) :
    (principalColumn γ 1 Z (fun i j => if i = j then 1 else 0)
      (fun j => d.m j t) (fun j x => d.φ j (x-d.X j t)) i) 2 2 =
      -deriv (jump γ) (d.m i t) := by
  have hm : ∑ j, d.m j t ≤ 2*V := by
    have hmass := d.label_total ht
    simp only [TrialBand.label_mass] at hmass
    exact hmass.trans hb
  have hu (j : κ) : (∫ x, d.φ j (x-d.X j t)) = 1 := by
    rw [integral_sub_right_eq_self,d.prob]
  have he := (hc (MassColumn.d (fun j => d.m j t) (fun j x => d.φ j (x-d.X j t)) i
    (fun j => d.pos j t ht) hm (fun j => integrable_of_integral_eq_one (hu j))
    (fun j x => d.nonneg j _) hu)).2.2.1
  exact le_antisymm he.2 he.1

theorem designated_column_eq {ι ν : Type} [Fintype ι] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {M : Labels ι κ ν → GasMatrix} (ht : t ∈ Icc 0 H)
    (hb : bandsMass a d k t ≤ 2*V) (hc : ColumnControl γ V h Z) (i : κ)
    (he : M (ld i) = principalColumn γ 1 Z (fun i j => if i = j then 1 else 0)
      (fun j => d.m j t) (fun j x => d.φ j (x-d.X j t)) i) :
    M (ld i) 2 2 = -deriv (jump γ) (d.m i t) := by
  rw [he]
  apply designated_column d ht _ hc i
  unfold bandsMass at hb
  linarith only [hb,a.nonneg_total ht,k.nonneg_total ht]

end Glass
