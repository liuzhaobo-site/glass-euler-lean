import TraceRH12

/-! The two tangent states automatically lie in the original compact
physical range. In the unqualified jump condition below no restriction
on the physicality of the possible states is necessary. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Glass.JumpSign12
variable {γ L T s : ℝ} {u v : State} {U W : Path} {z : ℝ × ℝ}

theorem tangent_range (hu : Conserved γ L T U)
    (hz : z ∈ strip L T) (ht : Tangent U z W) :
    ∀ᵐ y ∂volume.restrict (strip 2 2), Physical γ (W y.1 y.2) := by
  obtain ⟨K,hc,hk,hmem⟩ := hu.2.1
  obtain ⟨r,hr,ha⟩ := TendstoInMeasure.exists_seq_tendsto_ae' ht
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hr.eventually (zoom_conserved hu hz hc hk hmem))
  have hf (n : ℕ) : ∀ᵐ y ∂volume.restrict (strip 2 2), zoom U z (r (n+m)) y.1 y.2 ∈ K :=
    (hm (n+m) (Nat.le_add_left _ _)).1.strip_mem hc.measurableSet (hm (n+m) (Nat.le_add_left _ _)).2
  filter_upwards [ha,ae_all_iff.mpr hf] with y hy hy'
  exact hk (hc.isClosed.mem_of_tendsto (hy.comp (tendsto_add_atTop_nat m))
    (Eventually.of_forall hy'))

theorem front_states (hu : Conserved γ L T U) (hz : z ∈ strip L T)
    (ht : Tangent U z (frontPath s (1-s) u v)) : Physical γ u ∧ Physical γ v := by
  have ho : IsOpen (strip 2 2) := isOpen_Ioo.prod isOpen_Ioo
  have hc : Continuous (fun y : ℝ × ℝ => 1-s+s*y.1) := by fun_prop
  have h := tangent_range hu hz ht
  constructor
  · let A := strip 2 2 ∩ {y : ℝ × ℝ | y.2 < 1-s+s*y.1}
    have ha : IsOpen A := ho.inter (isOpen_lt continuous_snd hc)
    have hne : A.Nonempty := ⟨(1,1/2),by norm_num [A,strip]⟩
    have hm := ae_mono (Measure.restrict_mono (show A ⊆ strip 2 2 from inter_subset_left) le_rfl) h
    obtain ⟨y,hy,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (ha.measure_pos volume hne).ne' hm
    have hlt : y.2 < 1-s+s*y.1 := hy.2
    simpa only [frontPath,ite_eq_left hlt] using he
  let A := strip 2 2 ∩ {y : ℝ × ℝ | 1-s+s*y.1 < y.2}
  have ha : IsOpen A := ho.inter (isOpen_lt hc continuous_snd)
  have hne : A.Nonempty := ⟨(1,3/2),by norm_num [A,strip]⟩
  have hm := ae_mono (Measure.restrict_mono (show A ⊆ strip 2 2 from inter_subset_left) le_rfl) h
  obtain ⟨y,hy,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ha.measure_pos volume hne).ne' hm
  have hlt : 1-s+s*y.1 < y.2 := hy.2
  simpa only [frontPath,ite_eq_right (not_lt.mpr hlt.le)] using he

def MovingLiu (γ L T : ℝ) (U : Path) : Prop :=
  ∀ᵐ z ∂lengthOn univ, z ∈ strip L T →
    ∀ (u v : State) (s : ℝ), u ≠ v → s ≠ 0 →
      Tangent U z (frontPath s (1-s) u v) →
      New12.Liu γ u s (Real.log (pressure γ v) - Real.log (pressure γ u))

theorem moving_iff (hu : Conserved γ L T U) : LiuOnly γ L T U ↔ MovingLiu γ L T U := by
  constructor
  · intro h
    filter_upwards [h] with z hz hi u v s hne hs ht
    obtain ⟨hl,hr⟩ := front_states hu hi ht
    exact hz hi u v s hl hr hne hs ht
  intro h
  filter_upwards [h] with z hz hi u v s _ _ hne hs ht
  exact hz hi u v s hne hs ht

end Glass.JumpSign12
