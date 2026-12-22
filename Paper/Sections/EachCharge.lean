import Paper.Sections.Settled

/-! (8.9) for each nonzero KD row and all contributing AD rows,
before summing over payers or cells. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}
variable {φ : ℝ → ℝ} {w u z s x C K D : ℝ} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}

namespace MeshPlan

theorem each_charge (hm : MeshPlan a d k P c J O φ w)
    (hr : RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H)
    (r : ν) (i : κ) (hn : (P s x).kd r i ≠ 0) :
    let l := (P s x).payer r
    l ∈ J ∧ |x-c r| ≤ 2*w ∧ |x-a.X l s-2*√w| ≤ 7*w/2 ∧
    0 < k.m r s ∧
    ∀ v y, RoutedAt a d (P v y) c J w v y →
      (P v y).dest = r → ¬ Silent (P v y) → |x-y| ≤ 3*w := by
  intro l
  obtain ⟨hg,_,_,_,_,he⟩ := hr
  obtain ⟨hj,t,ht,hstep,hf⟩ := hg.payer (fun hz => hn (hz.2.2 r i).1) r
  have hk := ((he.kd r i).inputs_pos (Or.inr rfl) (k.density_pos hs x r)
    (d.density_pos hs x i) (Or.inl hn)).1
  obtain ⟨hpos,hφ⟩ := k.active r hs hk
  rw [(hm.stationary r).2.1,(hm.stationary r).2.2 s hs] at hφ
  have hb : |x-c r| ≤ 2*w := (lt_of_not_ge fun h =>
    hφ (leafShape_zero hm.kernel (mul_pos (by norm_num) hm.small.1) h)).le
  have hh := fun {y : ℝ} => charge_shift (y := y) hm.small.1 hm.kernel (a.lip l) (hm.left l).1 hf ht hs hstep hφ
  have hh' := (hh (show |c r-c r| ≤ w by simpa using hm.small.1.le)).2
  refine ⟨hj,hb,?_,hpos,?_⟩
  · rw [abs_le]
    constructor <;> linarith [hh'.1,hh'.2]
  intro v y hy hd ha
  have hcell := hy.cell ha
  rw [hd] at hcell
  exact (hh (hcell.trans (half_le_self hm.small.1.le))).1

theorem each_source (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B) (hk : StationaryFactors k P D V)
    (hr : RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H)
    (r : ν) (i : κ) (hn : (P s x).kd r i ≠ 0) :
    (∃ v ∈ Icc 0 s, ∃ y, (P v y).source r ≠ 0 ∧ |x-y| ≤ 3*w) ∧
    (∀ v y, RoutedAt a d (P v y) c J w v y →
      (P v y).source r ≠ 0 → |x-y| ≤ 3*w) ∧
    ∀ v y, RoutedAt a d (P v y) c J w v y →
      (P v y).dest = r → ∀ l j, (P v y).yad l j ≠ 0 → |x-y| ≤ 3*w := by
  obtain ⟨_,_,_,hmass,hnear⟩ := hm.each_charge hr hs r i hn
  have he (v y : ℝ) (hy : RoutedAt a d (P v y) c J w v y) (hb : (P v y).source r ≠ 0) :
      |x-y| ≤ 3*w := by
    have hd : (P v y).dest = r := by
      by_contra h
      exact hb (by simp [CrossingBook.source,h])
    exact hnear v y hy hd (fun hz => hb (hz.rates.2.2.1 r))
  obtain ⟨v,hv,y,hy,hb⟩ :=
    hk.source_witness (hm.good ht) r hs (hm.stationary r).1 hmass
  exact ⟨⟨v,hv,y,hb,he v y hy.1 hb⟩,he,fun u z hz hdest l j hrow =>
    hnear u z hz hdest (fun h => hrow (h.1 l j).2)⟩

end MeshPlan
end Glass
