import Paper.Sections.SweptTube
import Paper.Sections.BookFields

/-! §9.3. Pointwise upper bounds on the transverse mass of the union
of envelopes, including overlapping covers and both transverse bands. -/
open Set MeasureTheory
namespace Glass

variable {L : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {j : SpeedBand} {H V ω t : ℝ}
    (a : TrialBand (Fin L) .a H) (G : TrialBand κ j H)
    (d : TrialBand κ .d H) (k : TrialBand ν .k H)

private theorem swept_density_integrable (ht : t ∈ Icc 0 H) :
    Integrable (bandDensity G.X G.m G.φ t) :=
  integrable_finsetSum Finset.univ fun l _ => (G.label_spec ht l).2.2

theorem swept_cover (ht : t ∈ Icc 0 H) {S : Set ℝ} (hs : MeasurableSet S)
    (hcov : S ⊆ ⋃ l, Icc (a.X l t - 2*ω^4) (a.X l t + 2*ω^4)) :
    (∫ y in S, bandDensity G.X G.m G.φ t y) ≤ sweptCost a G ω t := by
  let U := fun l => Icc (a.X l t - 2*ω^4) (a.X l t + 2*ω^4)
  let f := bandDensity G.X G.m G.φ t
  have hi : Integrable f := swept_density_integrable G ht
  have hu (l) (_ : l ∈ Finset.univ) : Integrable ((U l).indicator f) :=
    hi.indicator measurableSet_Icc
  have hn (y) (l) : 0 ≤ (U l).indicator f y :=
    indicator_nonneg (fun z _ => G.density_nonneg t ht z) _
  rw [← integral_indicator hs]
  refine (integral_mono (hi.indicator hs) (integrable_finsetSum _ hu) ?_).trans_eq ?_
  · intro y
    by_cases hy : y ∈ S
    · obtain ⟨l,hl⟩ := mem_iUnion.mp (hcov hy)
      rw [indicator_of_mem hy]
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => (U i).indicator f y)
        (fun i _ => hn y i) (Finset.mem_univ l))
      rw [indicator_of_mem (show y ∈ U l from hl)]
    · rw [indicator_of_notMem hy]
      exact Finset.sum_nonneg fun i _ => hn y i
  rw [integral_finsetSum _ hu]
  exact Finset.sum_congr rfl fun _ _ => integral_indicator measurableSet_Icc

theorem swept_cover_pair (ht : t ∈ Icc 0 H) {S : Set ℝ} (hs : MeasurableSet S)
    (hcov : S ⊆ ⋃ l, Icc (a.X l t - 2*ω^4) (a.X l t + 2*ω^4)) :
    (∫ y in S, bandDensity d.X d.m d.φ t y + bandDensity k.X k.m k.φ t y) ≤
      sweptCost a d ω t + sweptCost a k ω t := by
  rw [integral_add (swept_density_integrable d ht).integrableOn
    (swept_density_integrable k ht).integrableOn]
  exact add_le_add (swept_cover a d ht hs hcov) (swept_cover a k ht hs hcov)

theorem swept_tube_pair (hH : 0 ≤ H) (hw : ω ∈ Ioc (0:ℝ) (1/16))
    (hL : L*ω^3 ≤ 1/16) (hd : d.total H ≤ 2*V) (hk : k.total H ≤ 2*V) :
    IntegrableOn (fun s => sweptCost a d ω s + sweptCost a k ω s) (Ioo 0 H) ∧
    (∫ s in Ioo 0 H, sweptCost a d ω s + sweptCost a k ω s) ≤ 2*ω*V := by
  obtain ⟨hi,h₁⟩ := swept_tube a d (fun h => nomatch h) hH hw hL hd
  obtain ⟨hj,h₂⟩ := swept_tube a k (fun h => nomatch h) hH hw hL hk
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Glass
