import Paper.Sections.MeshPlan

/-! §8.5. Actual input labels for positive mass. -/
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

theorem fixed (hm : MeshPlan a d k P c J O φ w)
    (hf : ∀ l ∈ J, a.m l 0 = max (runningDebit P H l H - runningGain P l H) 0) :
    FixedDebits a P J := by
  refine ⟨hf,fun l hl => ?_⟩
  filter_upwards [hm.routing] with s hs
  filter_upwards [hs] with x hx
  by_cases hz : Silent (P s x)
  · exact hz.rates.1 l
  exact (P s x).charge_zero l fun r he => hl (he ▸ (hx.payer hz r).1)

def RoutedRow (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν) (c : ν → ℝ) (J : Finset ι) (w h B s x : ℝ) : Prop :=
  RoutedAt a d (P s x) c J w s x ∧
    ∃ M Tad Tak Tkd, (P s x).Rules h B (a.labelDensity s x) (d.labelDensity s x)
      (k.labelDensity s x) M Tad Tak Tkd

theorem good (hm : MeshPlan a d k P c J O φ w) (ht : BookTrial a d k P h B) :
    ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, RoutedRow a d k P c J w h B s x := by
  filter_upwards [hm.routing,ht.rows] with s h₁ h₂
  exact h₁.and h₂

theorem charge (hm : MeshPlan a d k P c J O φ w)
    (hr : RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H) (l : ι)
    (hx : (P s x).charge l ≠ 0) :
    x ∈ Icc (-1:ℝ) 2 ∧ (∃ i, 0 < d.labelDensity s x i) ∧
      ∃ r, (P s x).payer r = l ∧ 0 < k.labelDensity s x r ∧ leafShape φ (2*w) (x-c r) ≠ 0 ∧
      ∃ t ∈ Icc 0 H, s ∈ Ico t (t+w) ∧ hitUpdate (a.X l) t (c r-2*√w) = a.X l 0 := by
  obtain ⟨hg,_,_,_,_,he⟩ := hr
  have hn : ¬ Silent (P s x) := fun h => hx (h.rates.1 l)
  obtain ⟨r,i,hp,hk,hd⟩ := he.of_charge (d.density_pos hs x) (k.density_pos hs x) l hx
  obtain ⟨_,ht⟩ := hg.payer hn r
  rw [hp] at ht
  refine ⟨hg.inside hn,⟨i,hd⟩,r,hp,hk,?_,ht⟩
  rw [TrialBand.labelDensity,(hm.stationary r).2.1,(hm.stationary r).2.2 s hs] at hk
  exact right_ne_zero_of_mul hk.ne'

theorem paid (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B) (hk : StationaryFactors k P D V)
    (hr : RoutedRow a d k P c J w h B s x) (hs : s ∈ Icc 0 H) (l : ι)
    (hx : (P s x).charge l ≠ 0) :
    |x-a.X l s-2*√w| ≤ 7*w/2 ∧ ∃ r, (P s x).payer r = l ∧
      ∃ v ∈ Icc 0 s, ∃ y, |x-y| ≤ 3*w ∧ (P v y).source r ≠ 0 ∧
      ∃ l' i, 0 < a.labelDensity v y l' ∧ 0 < d.labelDensity v y i := by
  obtain ⟨_,_,r,hpayer,hk',hh,t,ht',hstep,hf⟩ := hm.charge hr hs l hx
  have hpos := lt_of_le_of_ne (k.pos r s hs) (left_ne_zero_of_mul hk'.ne').symm
  obtain ⟨v,hv,y,⟨hy,_,_,_,_,he⟩,hn⟩ :=
    hk.source_witness (hm.good ht) r hs (hm.stationary r).1 hpos
  have hv' : v ∈ Icc 0 H := Icc_subset_Icc_right hs.2 hv
  obtain ⟨hd,hl⟩ := he.of_source (a.density_pos hv' y) (d.density_pos hv' y) r hn
  have hb := hy.cell (fun hz => hn (hz.rates.2.2.1 r))
  rw [hd] at hb
  obtain ⟨h₁,h₂,h₃⟩ := charge_shift hm.small.1 hm.kernel (a.lip l) (hm.left l).1
    hf ht' hs hstep hh (hb.trans (half_le_self hm.small.1.le))
  refine ⟨?_,r,hpayer,v,hv,y,h₁,hn,hl⟩
  rw [abs_le]
  constructor <;> linarith

end MeshPlan
end Glass
