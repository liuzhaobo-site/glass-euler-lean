import Paper.Sections.PaymentSite

/-! §8.5. Extract trace edges at positive density. -/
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

omit [Fintype ι] in
theorem TrialBand.active {j : SpeedBand} (F : TrialBand ι j H) (l : ι)
    (hu : u ∈ Icc 0 H) (hp : 0 < F.labelDensity u z l) :
    0 < F.m l u ∧ F.φ l (z-F.X l u) ≠ 0 :=
  ⟨lt_of_le_of_ne (F.pos l u hu) (left_ne_zero_of_mul hp.ne').symm,
    right_ne_zero_of_mul hp.ne'⟩

namespace MeshPlan

theorem compensate (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B) (l : ι) (hu : u ∈ Icc 0 H)
    (hp : 0 < a.labelDensity u z l)
    (hf : a.m l u ≤ ∫ s in Icc u H, debit P H l s) :
    AcousticTrace H w φ (MeshAcoustic a d) u z := by
  obtain ⟨hh,hz⟩ := a.active l hu hp
  rw [(hm.left l).2] at hz
  obtain ⟨s,hs,x,hr,hx⟩ := future_witness (hm.good ht) l hu (hh.trans_le hf)
  have hs' : s ∈ Icc 0 H := Icc_subset_Icc_left hu.1 hs
  obtain ⟨hx',hd,r,_,_,hk,t,ht',hstep,hhit⟩ := hm.charge hr hs' l hx
  exact .charge (a.lip l) (hm.left l).1 hhit ht' hs' hstep hk hu hs.1 hz
    ⟨hs',hx',Or.inr hd⟩

theorem launched (hm : MeshPlan a d k P c J O φ w)
    (ht : BookTrial a d k P h B) (hs : TotalStrength a d k P C K V)
    (i : κ) (hi : i ∈ O) (hu : u ∈ Icc 0 H) (hp : 0 < d.labelDensity u z i) :
    AcousticTrace H w φ (MeshAcoustic a d) u z := by
  obtain ⟨hh,hz⟩ := d.active i hu hp
  rw [(hm.right i).2] at hz
  obtain ⟨s,hs₀,x,⟨hg,_,_,_,_,he⟩,hx⟩ :=
    hs.birth_witness (hm.good ht) i hu (hm.ordinary i hi) hh
  have hs' : s ∈ Icc 0 H := Icc_subset_Icc_right hu.2 hs₀
  obtain ⟨hw,l,ha,_⟩ := he.of_birth (a.density_pos hs' x) (d.density_pos hs' x)
    (k.density_pos hs' x) i hx
  have hn : ¬ Silent (P s x) := fun h => hx (h.rates.2.1 i)
  obtain ⟨t,ht',hstep,hl⟩ := hg.launch hn i hw
  exact .birth (d.lip i) (hm.right i).1 ht' hstep hl (hg.cell hn) hu hs₀.2 hz
    ⟨hs',hg.inside hn,Or.inl ⟨l,ha⟩⟩

end MeshPlan
end Glass
