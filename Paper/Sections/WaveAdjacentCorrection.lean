import Paper.Sections.WaveAdjacent
import Paper.Sections.TransverseRate

/-! §8.1–3. At an adjacent split the additional exponential correction
is exactly the integral over the left member's envelope. -/
open Set MeasureTheory Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H t w : ℝ} {L : ℕ} {H₀ : ℝ → ℝ} {a : TrialBand (Fin L) .a H}
    {i j : Fin L}

theorem preceding_disjoint (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ)
    (w t : ℝ) (i : Fin L) :
    Disjoint (precedingWaves a H₀ w t i) (Ioc (waveLeft a H₀ w t i) (waveRight a H₀ w t i)) := by
  apply Set.disjoint_left.mpr
  intro x hx hi
  obtain ⟨l,hl⟩ := mem_iUnion.mp hx
  obtain ⟨h,hx⟩ := mem_iUnion.mp hl
  exact hi.1.not_ge (hx.2.trans h)

theorem AdjacentGaps.preceding (hd : AdjacentGaps a H₀ w t) (hc : IsCutProfile H₀)
    (hw : 0 < w) (hs : SharedSpeed a H₀ w) (ht : t ∈ Icc 0 H)
    (hij : j.val = i.val + 1)
    (hz : groupWeight H₀ w (fun k => a.X k 0) t i j = 0) :
    precedingWaves a H₀ w t j = precedingWaves a H₀ w t i ∪
      Ioc (waveLeft a H₀ w t i) (waveRight a H₀ w t i) := by
  have hmono := hd.ordered hc hw hs ht
  have hgap := hd.edge_order hc hw hs ht (by omega : i ≤ j) (not_lt.mpr hz.le)
  have hl : waveLeft a H₀ w t i ≤ waveLeft a H₀ w t j := by
    obtain ⟨h₁,h₂⟩ := wave_self_bounds hc hw a t i
    linarith only [h₁,h₂,hgap,pow_pos hw 5]
  ext x
  simp only [precedingWaves,mem_iUnion,mem_union]
  constructor
  · rintro ⟨k,hk,hx⟩
    have hki : k ≤ i := by
      by_contra! h
      have hu : a.X j t ≤ a.X k t := hmono (by omega : j ≤ k)
      linarith only [hu,(wave_self_bounds hc hw a t j).1,
        (wave_self_bounds hc hw a t k).2,hk,pow_pos hw 5]
    by_cases hp : 0 < groupWeight H₀ w (fun k => a.X k 0) t k i
    · obtain ⟨hl',hr'⟩ := wave_edges_eq (a := a) hc hw hp
      right
      rwa [← hl',← hr']
    exact Or.inl ⟨k,hd.edge_order hc hw hs ht hki hp,hx⟩
  rintro (⟨k,hk,hx⟩|hx)
  · exact ⟨k,hk.trans hl,hx⟩
  exact ⟨i,hgap,hx⟩

variable {γ V J : ℝ} {p : State} {U : Path} {A : ℝ → GasMatrix}

theorem AdjacentGaps.correction {ι : Type} [Fintype ι] {q : ℝ → ι → ℝ → ℝ}
    {v : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}
    (hd : AdjacentGaps a H₀ w t) (hc : IsCutProfile H₀)
    (hw : 0 < w) (hs : SharedSpeed a H₀ w) (ht : t ∈ Icc 0 H)
    (hij : j.val = i.val + 1)
    (hz : groupWeight H₀ w (fun k => a.X k 0) t i j = 0)
    (sys : TrialSystem γ H V J p U A q v R) :
    speedCorrection γ (q t) (R t) (precedingWaves a H₀ w t j) -
      speedCorrection γ (q t) (R t) (precedingWaves a H₀ w t i) =
      ∫ x in waveLeft a H₀ w t i..waveRight a H₀ w t i,
        ∑ e ∈ transverseLabels γ (R t), q t e x * soundRate γ (R t e) := by
  have h : waveLeft a H₀ w t i ≤ waveRight a H₀ w t i := by
    obtain ⟨h₁,h₂⟩ := wave_self_bounds hc hw a t i
    linarith only [h₁,h₂,pow_pos hw 5]
  rw [hd.preceding hc hw hs ht hij hz]
  exact sys.correction_add ht h (preceding_disjoint a H₀ w t i)

theorem AdjacentGaps.correction_dk {κ ν : Type} [Fintype κ] [Fintype ν]
    {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {v m : ℝ → Labels (Fin L) κ ν → ℝ} {R : ℝ → Labels (Fin L) κ ν → GasMatrix}
    (hd : AdjacentGaps a H₀ w t) (hc : IsCutProfile H₀)
    (hw : 0 < w) (hs : SharedSpeed a H₀ w) (ht : t ∈ Icc 0 H)
    (hij : j.val = i.val + 1)
    (hz : groupWeight H₀ w (fun k => a.X k 0) t i j = 0)
    (hg : 1 < γ) (hm : BookMotion a d k γ p U A v m R) :
    let z : κ ⊕ ν → Labels (Fin L) κ ν := Sum.elim ld lk
    speedCorrection γ (bandsQ a d k t) (R t) (precedingWaves a H₀ w t j) -
      speedCorrection γ (bandsQ a d k t) (R t) (precedingWaves a H₀ w t i) =
      ∫ x in waveLeft a H₀ w t i..waveRight a H₀ w t i,
        labelRateSum γ (fun u => bandsQ a d k t (z u)) (fun u => R t (z u)) x := by
  intro z
  have hn : 0 ≤ bandsMass a d k H := by
    have hH := right_mem_Icc.mpr (ht.1.trans ht.2)
    exact add_nonneg (add_nonneg (a.nonneg_total hH) (d.nonneg_total hH)) (k.nonneg_total hH)
  have sys := hm.preliminary (V := bandsMass a d k H + 1)
    (right_mem_Icc.mpr (ht.1.trans ht.2)) (by positivity) (by linarith)
  rw [hd.correction hc hw hs ht hij hz sys]
  apply intervalIntegral.integral_congr
  intro x _
  rw [labelRateSum,Fintype.sum_sum_type]
  exact hm.transverse_sum hg ht (fun e => bandsQ a d k t e x * soundRate γ (R t e))

end Glass
