import Paper.Sections.SameFamily
import Paper.Sections.GapFirst

/-! §8.3. A simultaneous continuation principle for finitely many
envelope gaps. No charging of the same gap on successive time steps. -/
noncomputable section
open Set MeasureTheory Function Filter Real
open scoped NNReal Classical
namespace Glass

variable {H V K b : ℝ}

/-- First zero among a finite family. The assumption is only a prefix
estimate conditional on the simultaneous nonnegativity on that prefix. -/
theorem finite_gap_first {ι : Type*} [Finite ι] (d : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (d i) (Icc 0 H)) (hp : ∀ i, 0 < d i 0)
    (hpre : ∀ b ∈ Icc 0 H, (∀ t ∈ Icc 0 b, ∀ i, 0 ≤ d i t) → ∀ i, d i 0/2 ≤ d i b) :
    ∀ b ∈ Icc 0 H, ∀ i, d i 0/2 ≤ d i b := by
  let S := ⋃ i, {u ∈ Icc (0:ℝ) H | d i u = 0}
  have hs : IsClosed S := isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.isClosed_eq (hc i) continuousOn_const
  have hsub : S ⊆ Icc (0:ℝ) H := by
    intro t ht
    obtain ⟨_,h⟩ := mem_iUnion.mp ht
    exact h.1
  have hzero (t : ℝ) (ht : t ∈ Icc 0 H) (i : ι) (hd : d i t ≤ 0) :
      ∃ u ∈ S, u ≤ t := by
    have sub : Icc (0:ℝ) t ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht.1 ((hc i).mono sub)
      (show (0:ℝ) ∈ Icc (d i t) (d i 0) from ⟨hd,(hp i).le⟩)
    exact ⟨u,mem_iUnion.mpr ⟨i,sub hu,he⟩,hu.2⟩
  have hempty : ¬S.Nonempty := by
    intro hn
    obtain ⟨b,hb,hmin⟩ := (isCompact_Icc.of_isClosed_subset hs hsub).exists_isLeast hn
    have hb' := hsub hb
    have hnn (t : ℝ) (ht : t ∈ Icc 0 b) (i : ι) : 0 ≤ d i t := by
      by_contra! hneg
      have hmem := Icc_subset_Icc_right hb'.2 ht
      have sub : Icc (0:ℝ) t ⊆ Icc 0 H := Icc_subset_Icc_right hmem.2
      obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht.1 ((hc i).mono sub)
        (show (0:ℝ) ∈ Icc (d i t) (d i 0) from ⟨hneg.le,(hp i).le⟩)
      have he' : u ∈ S := mem_iUnion.mpr ⟨i,sub hu,he⟩
      have hut : u = t := le_antisymm hu.2 (ht.2.trans (hmin he'))
      exact hneg.ne (hut ▸ he)
    obtain ⟨i,_,hi⟩ := mem_iUnion.mp hb
    linarith only [hpre b hb' hnn i,hi,hp i]
  intro b hb
  apply hpre b hb
  intro t ht i
  by_contra! hn
  obtain ⟨u,hu,_⟩ := hzero t (Icc_subset_Icc_right hb.2 ht) i hn.le
  exact hempty ⟨u,hu⟩

/-- Restrict only the time of integration, keeping the original trial
bands and their common full-time total mass bounds. -/
theorem split_first_prefix {κ ν : Type} [Fintype κ] [Fintype ν]
    {F : TrialBand κ .d H} {G : TrialBand ν .k H} {d X : ℝ → ℝ} {L : ℝ≥0} {r : ℝ}
    (hb : b ∈ Icc 0 H) (hK : 0 ≤ K) (hsmall : 8*K*V ≤ 1/2)
    (hX : LipschitzOnWith L X (Icc 0 H)) (hs : InSpeedBand H .a X)
    (hf : F.total H ≤ 2*V) (hg : G.total H ≤ 2*V)
    (ha : AbsolutelyContinuousOnInterval d 0 b) (h₀ : 0 < d 0)
    (hder : ∀ᵐ t ∂volume.restrict (Icc 0 b), 0 ≤ d t →
      -K * (∫ z in (0:ℝ)..d t, bandDensity F.X F.m F.φ t (X t+r+z) +
        bandDensity G.X G.m G.φ t (X t+r+z)) ≤ deriv d t) :
    d 0/2 ≤ d b := by
  have hH := hb.1.trans hb.2
  have hV : 0 ≤ V := by linarith only [hf,F.nonneg_total (right_mem_Icc.mpr hH)]
  have sub : Icc (0:ℝ) b ⊆ Icc 0 H := Icc_subset_Icc_right hb.2
  let Y := fun t => X t+r
  let Q := fun t x => bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x
  have hn (t) (ht : t ∈ Icc 0 H) (x) : 0 ≤ Q t x :=
    add_nonneg (F.density_nonneg t ht x) (G.density_nonneg t ht x)
  have hy : ContinuousOn Y (Icc 0 H) := hX.continuousOn.add continuousOn_const
  have hc : ContinuousOn (uncurry Q) (Icc 0 H ×ˢ univ) :=
    F.density_continuous.add G.density_continuous
  have htr (z : ℝ) : (∫ t in Icc 0 b, Q t (Y t + z)) ≤ 8*V := by
    have hi : IntegrableOn (fun t => Q t (Y t+z)) (Icc 0 H) :=
      (F.translated_integrable hy z).add (G.translated_integrable hy z)
    refine (setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Icc
      (fun t ht => hn t ht _)) sub.eventuallySubset).trans ?_
    simp only [Y,add_assoc]
    exact F.translate_pair G (i:=.a) (fun h => nomatch h) (fun h => nomatch h) hH hX hs hf hg (r+z)
  exact gap_first (Q:=Q) (Y:=Y) hb.1 hK (by positivity : 0 ≤ 8*V)
    (by linarith only [hsmall]) ha h₀ (hy.mono sub)
    (hc.mono fun _ h => ⟨sub h.1,h.2⟩) (fun t ht => hn t (sub ht))
    (fun z _ => htr z) hder b (right_mem_Icc.mpr hb.1)

end Glass
