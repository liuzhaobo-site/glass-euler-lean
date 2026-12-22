import Paper.Sections.AcousticMotion

/-! §§8.1, 8.4. Ordinary d centres on the full time slab. The existing
launchD uses the launch position and velocity −1 before the batch starts.
No matching of left and right derivatives at the launch time is needed. -/
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace Glass

variable {τ H y : ℝ} {X v : ℝ → ℝ} {K : ℝ≥0}

theorem launchD_ae {P : ℝ → ℝ → Prop}
    (hpre : ∀ t ∈ Icc 0 H, t < τ → P t (-1))
    (hpost : ∀ᵐ t ∂volume.restrict (Icc τ H), ∃ u, P t u ∧ HasDerivAt X u t) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ u, P t u ∧ HasDerivAt (launchD τ X) u t := by
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hpost, volume.ae_ne τ] with t hd hn ht
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨-1, hpre t ht h, ?_⟩
    apply (((hasDerivAt_id' t).const_sub τ).const_add (X τ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with s hs
    exact launchD_before hs.le X
  · obtain ⟨u,hu,hx⟩ := hd ⟨h.le,ht.2⟩
    refine ⟨u,hu,hx.congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds h] with s hs
    exact launchD_after hs.le X

theorem launchD_acoustic
    (ha : ∀ᵐ t ∂volume.restrict (Icc τ H), ∃ u, |u+1| < 1/2 ∧ HasDerivAt X u t) :
    AcousticBand H 1 (launchD τ X) :=
  launchD_ae (P := fun _ u => |u+1| < 1/2) (by intros; norm_num) ha

theorem launchD_flow
    (hd : ∀ᵐ t ∂volume.restrict (Icc τ H), HasDerivAt X (v t) t) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      HasDerivAt (launchD τ X) (if t < τ then -1 else v t) t := by
  have h := launchD_ae (τ := τ) (H := H) (X := X)
    (P := fun t u => u = if t < τ then -1 else v t)
    (fun _ _ ht => (ite_eq_left ht).symm) (by
      filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with t ht hmem
      exact ⟨v t,(ite_eq_right (not_lt.mpr hmem.1)).symm,ht⟩)
  filter_upwards [h] with t ht
  obtain ⟨u,rfl,hu⟩ := ht
  exact hu

theorem launchD_joint {Ω : Type*} [TopologicalSpace Ω] {Z : Ω → ℝ → ℝ}
    (ht : τ ≤ H)
    (hc : ContinuousOn (fun p : Ω × ℝ => Z p.1 p.2) (univ ×ˢ Icc τ H)) :
    ContinuousOn (fun p : Ω × ℝ => launchD τ (Z p.1) p.2) (univ ×ˢ Icc 0 H) := by
  have hm : Continuous (fun p : Ω × ℝ => max p.2 τ) := continuous_snd.max continuous_const
  have hp : MapsTo (fun p : Ω × ℝ => (p.1, max p.2 τ)) (univ ×ˢ Icc 0 H) (univ ×ˢ Icc τ H) :=
    fun _ h => ⟨h.1, le_max_right _ _, max_le h.2.2 ht⟩
  exact (hc.comp (continuous_fst.prodMk hm).continuousOn hp).add (hm.sub continuous_snd).continuousOn

theorem launchD_extension (ht : τ ∈ Icc 0 H) (hy : X τ = y)
    (hl : LipschitzOnWith K X (Icc τ H))
    (ha : ∀ᵐ t ∂volume.restrict (Icc τ H), ∃ u, |u+1| < 1/2 ∧ HasDerivAt X u t) :
    (∀ s ≤ τ, launchD τ X s = y + τ - s) ∧ launchD τ X τ = y ∧
    EqOn (launchD τ X) X (Ici τ) ∧ LipschitzOnWith 2 (launchD τ X) (Icc 0 H) ∧
    AcousticBand H 1 (launchD τ X) ∧ InSpeedBand H .d (launchD τ X) := by
  have hb := launchD_acoustic ha
  have hL := launchD_lipschitz ht.2 hl
  refine ⟨fun s hs => ?_,(launchD_after le_rfl X).trans hy,
    fun _ hs => launchD_after hs X,?_,hb,?_⟩
  · rw [launchD_before hs,hy,add_sub_assoc]
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht'
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm,dist_comm s t]
      exact this t ht' s hs (le_of_not_ge hst)
    obtain ⟨h₁,h₂⟩ := acoustic_secants hL hb hs ht' hst
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst),abs_le]
    norm_num
    constructor <;> linarith
  · filter_upwards [hb] with t ht'
    obtain ⟨u,hu,hd⟩ := ht'
    exact ⟨u,((SpeedBand.acoustic (Or.inr rfl) hu).resolve_left (by norm_num)).2,hd⟩

end Glass

