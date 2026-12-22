import JumpAtom12
import SpatialTraces12
import Conserved12

/-! Every nonzero coefficient of the spatial series is a genuine
space-time shock, with the Euler production factor. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12
open New12
variable {γ L T ρ : ℝ} {p : State} {U : Path}

def ShockAtom (γ L : ℝ) (U : Path) (t x : ℝ) : Prop :=
  x ∈ Ioo 0 L ∧ ∃ u v : State, ∃ s : ℝ,
    u ≠ v ∧ s ≠ 0 ∧ Physical γ u ∧ Physical γ v ∧ SpatialTrace L (U t) x u v ∧
    Tangent U (t,x) (frontPath s (1-s) u v) ∧
    s • (v-u) = flux γ v - flux γ u ∧
    jumpGain γ L (U t) x = -s * (entropy γ v - entropy γ u) ∧
    let b := |Real.log (pressure γ v) - Real.log (pressure γ u)|
    0 < b ∧ jumpGain γ L (U t) x / b = |s| * jump γ b / b

theorem atom_support (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {u | Physical γ u}) (hb : Budget L T p ρ U)
    (ha : Admissible γ L T U) :
    ∀ᵐ t ∂dx T, ∀ x : ℝ, 0 ≤ jumpGain γ L (U t) x ∧
      (jumpGain γ L (U t) x ≠ 0 → ShockAtom γ L U t x) := by
  have hl := conservation_timeLip hg hL hT hr hk hb ha.1 ha.2.2.1
  filter_upwards [ae_restrict_of_ae (slice_tangents_ae hl),
    ae_restrict_mem measurableSet_Ioo] with t ht he
  have hnear := hb.2 t (Ioo_subset_Icc_self he)
  obtain ⟨g,heq,tr⟩ := near_traces hr hnear
  intro x
  by_cases h : jumpGain γ L (U t) x = 0
  · exact ⟨h.ge,fun hn => (hn h).elim⟩
  have hx : x ∈ Ioo 0 L := by
    by_contra hnot
    exact h (by simp [jumpGain,hnot])
  obtain ⟨u,hu,v,hv,htr⟩ := tr x hx
  have htrace := htr.trace hx heq
  have hne : u ≠ v := by
    intro eq
    subst v
    exact h ((jumpGain_eq (s:=0) hg hr hk hnear (by simp) hx hu hv htrace).trans (by simp))
  obtain ⟨s,hs⟩ := ht he x u v hne htrace
  have htan := hs.tangent ha.1 hb he hx
  obtain ⟨hrh,hliu⟩ := tangent_liu hg ha hb ⟨he,hx⟩ (hk hu) (hk hv) hne htan
  have heq' := jumpGain_eq hg hr hk hnear hrh hx hu hv htrace
  have hn : s ≠ 0 := by
    intro hzero
    exact h (heq'.trans (by rw [hzero]; simp))
  have hpos := (jump_all_pairs hg (hk hu) (hk hv) hrh).mp
    ((liu_entropy hg (hk hu) (hk hv) hne hn hrh).1.mp (hliu.resolve_left hn))
  obtain ⟨hb',hd,_⟩ := production_density hg (hk hu) (hk hv) hne hn hrh hpos
  refine ⟨hpos.trans_eq heq'.symm,fun _ =>
    ⟨hx,u,v,s,hne,hn,hk hu,hk hv,htrace,htan,hrh,heq',hb',?_⟩⟩
  rw [heq']
  exact hd

end Glass.JumpSign12

