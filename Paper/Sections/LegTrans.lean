import Paper.Sections.Charts
import Paper.Sections.Join

/-! Concatenation in primitive coordinates, with admissibility in conserved
coordinates and a common total variation bound. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Glass

def Leg (γ L T η : ℝ) (a b : State) : Prop :=
  0 < T ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ f : Profile, Near L a ε f →
    ∃ w : Path, Admissible γ L T (fun t x => conserved γ (w t x)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂dx L, PhysicalW (w t x)) ∧ TimeLip L T w ∧
      SliceEq L (w 0) f ∧ SliceEq L (w T) (const b) ∧
      TimeContinuous L T (fun t x => conserved γ (w t x)) ∧
      ∀ t ∈ Icc 0 T, tv L (w t) ≤ ENNReal.ofReal η

theorem near_const {L ρ : ℝ} (hρ : 0 ≤ ρ) (p : State) : Near L p ρ (const p) := by
  refine near_limit (a := 0) ⟨le_rfl,hρ⟩ (by simp [const]) ?_
  have hs : (const p '' Ioo 0 L).Subsingleton := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    rfl
  rw [eVariationOn.constant_on hs]
  exact bot_le

/-- Match L¹ traces without assuming that the two paths lie in the same
small ball of profiles. -/
theorem join_timeContinuous {L T S : ℝ} {U V : Path}
    (hu : TimeContinuous L T U) (hv : TimeContinuous L S V)
    (hT : 0 < T) (hS : 0 < S) (he : SliceEq L (U T) (V 0)) :
    TimeContinuous L (T+S) (joinPath U V T) := by
  have hm : MapsTo (fun t => t - T) (Icc T (T+S)) (Icc 0 S) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hr (t : ℝ) (ht : t ∈ Icc T (T+S)) :
      SliceEq L (joinPath U V T t) (V (t-T)) := by
    rcases ht.1.eq_or_lt with h|h
    · subst t
      rw [joinPath,ite_eq_left le_rfl,sub_self]
      exact he
    · rw [joinPath,ite_eq_right (not_le.mpr h)]
      exact EventuallyEq.rfl
  intro s hs
  refine ⟨?_,?_⟩
  · by_cases h : s ≤ T
    · rw [joinPath,ite_eq_left h]
      exact (hu s ⟨hs.1,h⟩).1
    · rw [joinPath,ite_eq_right h]
      exact (hv _ (hm ⟨le_of_not_ge h,hs.2⟩)).1
  rw [← Icc_union_Icc_eq_Icc hT.le (le_add_of_nonneg_right hS.le),nhdsWithin_union,tendsto_sup]
  constructor
  · by_cases h : s ∈ Icc 0 T
    · apply (hu s h).2.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [joinPath,joinPath,ite_eq_left ht.2,ite_eq_left h.2]
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [isClosed_Icc.closure_eq])]
      exact tendsto_bot
  · by_cases h : s ∈ Icc T (T+S)
    · have hd : ContinuousWithinAt (fun t => t - T) (Icc T (T+S)) s :=
        (continuous_id.sub continuous_const).continuousWithinAt
      apply ((hv _ (hm h)).2.comp (hd.tendsto_nhdsWithin hm)).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (l1_of_eq (hr t ht) (hr s h)).symm
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [isClosed_Icc.closure_eq])]
      exact tendsto_bot

theorem leg_trans {γ L T S η : ℝ} {a b c : State}
    (hg : 1 < γ) (h : Leg γ L T η a b) (k : Leg γ L S η b c) :
    Leg γ L (T+S) η a c := by
  obtain ⟨hT,ε,hε,hu⟩ := h
  obtain ⟨hS,δ,hδ,hv⟩ := k
  obtain ⟨v,hv',pv,lv,iv,ev,cv,bv⟩ := hv (const b) (near_const hδ.le b)
  refine ⟨add_pos hT hS,ε,hε,?_⟩
  intro f hf
  obtain ⟨u,hu',pu,lu,iu,eu,cu,bu⟩ := hu f hf
  have he : SliceEq L (u T) (v 0) := EventuallyEq.trans eu (EventuallyEq.symm iv)
  let U : Path := fun t x => conserved γ (u t x)
  let V : Path := fun t x => conserved γ (v t x)
  have he' : SliceEq L (U T) (V 0) := by
    filter_upwards [he] with x hx using congrArg (conserved γ) hx
  have hjoin : (fun t x => conserved γ (joinPath u v T t x)) = joinPath U V T := by
    funext t x
    by_cases ht : t ≤ T <;> simp [joinPath,ht,U,V]
  refine ⟨joinPath u v T,?_,?_,join_timeLip lu lv hT hS he,join_initial hT iu,
    join_terminal hS ev,?_,?_⟩
  · rw [hjoin]
    exact join_admissible hg hT hS hu' hv' cu cv he'
  · intro t ht
    by_cases h : t ≤ T
    · rw [joinPath, ite_eq_left h]
      exact pu t ⟨ht.1,h⟩
    · rw [joinPath, ite_eq_right h]
      exact pv _ ⟨sub_nonneg.mpr (le_of_not_ge h), by linarith [ht.2]⟩
  · rw [hjoin]
    exact join_timeContinuous cu cv hT hS he'
  · intro t ht
    by_cases h : t ≤ T
    · rw [joinPath, ite_eq_left h]
      exact bu t ⟨ht.1,h⟩
    · rw [joinPath, ite_eq_right h]
      exact bv _ ⟨sub_nonneg.mpr (le_of_not_ge h), by linarith [ht.2]⟩

end Glass
