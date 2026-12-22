import Paper.Sections.ReverseTarget

/-! Lemma 6.1. At fixed precision, joint continuity of the reconstructed
states gives parameter continuity in the uniform-in-time L¹ topology. -/
open Set MeasureTheory Filter
open scoped Topology
namespace Glass

private theorem joint_eventually_sup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set X} {S : Set Y} (hs : IsCompact S) {f : X → Y → State}
    (h : ContinuousOn (fun z : X × Y => f z.1 z.2) (D ×ˢ S))
    {a : X} (ha : a ∈ D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝[D] a, ∀ y ∈ S, ‖f z y - f a y‖ < ε := by
  have hc : ContinuousOn (fun z : X × Y => f a z.2) (D ×ˢ S) :=
    h.comp (f := fun z : X × Y => (a,z.2))
      (continuous_const.prodMk continuous_snd).continuousOn (fun _ hz => ⟨ha,hz.2⟩)
  obtain ⟨G,hG,heq⟩ := continuousOn_iff'.mp (h.sub hc).norm (Iio ε) isOpen_Iio
  have hsub : ({a} : Set X) ×ˢ S ⊆ G := by
    rintro ⟨x,y⟩ ⟨(rfl : x = a),hy⟩
    refine (show (x,y) ∈ G ∩ (D ×ˢ S) from ?_).1
    rw [← heq]
    exact ⟨by simpa using he,ha,hy⟩
  obtain ⟨U,V,hU,_,ha',hs',huv⟩ := generalized_tube_lemma isCompact_singleton hs hG hsub
  have hu : U ∈ 𝓝[D] a := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (singleton_subset_iff.mp ha'))
  filter_upwards [hu,self_mem_nhdsWithin] with z hz hzd
  intro y hy
  have hmem : (z,y) ∈ G ∩ (D ×ˢ S) := ⟨huv ⟨hz,hs' hy⟩,hzd,hy⟩
  rw [← heq] at hmem
  exact hmem.1

private theorem unit_l1_bound {f g : Profile} {ε : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, ‖f x-g x‖ < ε) : ‖l1 1 f g‖ ≤ ε := by
  have hvol : volume (Ioo (0:ℝ) 1) < ⊤ := by simp [Real.volume_Ioo]
  refine (norm_setIntegral_le_of_norm_le_const (f := fun x => ‖f x-g x‖)
    (C := ε) hvol (fun x hx => ?_)).trans_eq ?_
  · rw [norm_norm]
    exact (h x (Ioo_subset_Icc_self hx)).le
  rw [Real.volume_real_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1),sub_zero,mul_one]

theorem trial_continuous_of_joint {X : Type*} [TopologicalSpace X] {U : X → Path} {H : ℝ}
    (h : ContinuousOn (fun z : X × ℝ × ℝ => U z.1 z.2.1 z.2.2)
      (univ ×ˢ Icc 0 H ×ˢ Icc 0 1)) : TrialContinuous H U := by
  constructor
  · intro a s hs
    have hc : ContinuousOn (fun z : ℝ × ℝ => U a z.1 z.2) (Icc 0 H ×ˢ Icc 0 1) :=
      h.comp (f := fun z => (a,z)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hz => ⟨mem_univ _,hz⟩)
    have hf : ContinuousOn (U a s) (Icc (0:ℝ) 1) :=
      hc.comp (f := fun x => (s,x)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨hs,hx⟩)
    refine ⟨hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self,Metric.tendsto_nhds.mpr ?_⟩
    intro ε he
    filter_upwards [joint_eventually_sup isCompact_Icc (f := U a) hc hs (half_pos he)] with t ht
    rw [dist_zero_right]
    exact (unit_l1_bound ht).trans_lt (half_lt_self he)
  intro a ε he
  have hp := joint_eventually_sup (isCompact_Icc.prod isCompact_Icc)
    (f := fun z p => U z p.1 p.2) h (mem_univ a) (half_pos he)
  rw [nhdsWithin_univ] at hp
  filter_upwards [hp] with z hz
  intro s hs
  exact (le_abs_self _).trans_lt ((unit_l1_bound (f := U z s) (g := U a s)
    (fun x hx => hz (s,x) ⟨hs,hx⟩)).trans_lt (half_lt_self he))

end Glass
