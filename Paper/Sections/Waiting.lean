import Paper.Sections.Join
import Paper.Sections.WaitConst

open MeasureTheory Set Filter
namespace Glass
variable {γ L T R ρ : ℝ} {q p : State} {U : Path} {φ : Test} {E Q : State → ℝ}


/-- A physical constant is an actual admissible trajectory. -/
theorem constant_admissible (hL : 0 < L) (hT : 0 < T) (hq : Physical γ q) :
    Admissible γ L T (fun _ => const q) := by
  have he {φ : Test} (hp : IsTest L T φ) (E Q : State → ℝ) :
      weak L T (fun _ => const q) E Q φ = 0 := by
    have hw := (constant_tail (T := 0) hL hT.le hp (E q) (Q q)).2
    have hz (x : ℝ) : φ (0,x) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl (0:ℝ)) (hp.2.2 h).1.1)
    have hm : volume.restrict (strip L T) = volume.restrict (Ico 0 T ×ˢ Ioo 0 L) := by
      rw [strip, Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Ico,
        Measure.prod_restrict]
    unfold weak
    rw [hm]
    simpa only [const,hz,mul_zero,integral_zero,neg_zero] using hw
  exact ⟨aestronglyMeasurable_const, ⟨{q},isCompact_singleton,singleton_subset_iff.mpr hq,
    fun _ _ => Eventually.of_forall fun _ => mem_singleton q⟩, fun _ _ hp => he hp _ _,
    fun _ _ _ _ hp _ => (he hp _ _).ge⟩

theorem reach_self (hL : 0 < L) (hT : 0 < T) (hq : Physical γ q)
    (hn : Near L p ρ (const q)) : Reach γ L T p ρ (const q) q := by
  refine ⟨hT,hq,fun _ => const q,constant_admissible hL hT hq,
    ⟨fun _ _ => ⟨hn.1, ?_⟩, fun _ _ => hn⟩,EventuallyEq.rfl,EventuallyEq.rfl⟩
  simp [l1]
  exact tendsto_const_nhds


theorem reach_trans {f : Profile} {S : ℝ} {v : State}
    (hg : 1 < γ) (ha : Reach γ L T p ρ f q)
    (hb : Reach γ L S p ρ (const q) v) :
    Reach γ L (T+S) p ρ f v := by
  obtain ⟨hT,_,U,hu,bu,hi,he⟩ := ha
  obtain ⟨hS,hv,V,hw,bw,hq,hf⟩ := hb
  have h : SliceEq L (U T) (V 0) := by
    unfold SliceEq at he hq ⊢
    exact he.trans hq.symm
  obtain ⟨hU,hB⟩ := concatenate hg hT hS hu hw bu bw h
  exact ⟨add_pos hT hS,hv,joinPath U V T,hU,hB,join_initial hT hi,join_terminal hS hf⟩

theorem reach_wait {f : Profile} (hg : 1 < γ) (hL : 0 < L)
    (h : Reach γ L T p ρ f q) (htr : T ≤ R) : Reach γ L R p ρ f q := by
  rcases htr.eq_or_lt with rfl | htr
  · exact h
  have hn : Near L p ρ (const q) := by
    obtain ⟨hT,_,U,_,hb,_,he⟩ := h
    exact near_slice_eq (hb.2 T (right_mem_Icc.mpr hT.le)) he
  have he := reach_trans hg h (reach_self hL (sub_pos.mpr htr) h.2.1 hn)
  rwa [show T+(R-T)=R by ring] at he

theorem free_upper_of_termination (term : TerminationTarget)
    {γ : ℝ} (hg : 1 < γ) {p : State} (hp : Physical γ p) :
    ∃ c r A : ℝ, 0 < c ∧ 0 < r ∧ 0 < A ∧
    ∀ L ρ δ : ℝ, 0 < L → 0 < ρ → ρ ≤ r → 0 < δ → δ ≤ c * ρ →
    A * (L * (1 + δ / ρ^3)) ∈ FreeTimes γ L p ρ δ := by
  obtain ⟨c,r,A,hc,hr,hA,arr⟩ := free_arrival_of_termination term hg hp
  refine ⟨c,r,A,hc,hr,hA,?_⟩
  intro L ρ δ hL hρ hρr hd hd'
  refine ⟨by positivity, ?_⟩
  intro f hf
  obtain ⟨T,q,h,hb⟩ := arr L ρ δ hL hρ hρr hd hd' f hf
  exact ⟨q,reach_wait hg hL h hb⟩

end Glass

