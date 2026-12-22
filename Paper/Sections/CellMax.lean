import Paper.Sections.Bootstrap

/-! §9.1. Continuity of the elapsed-time maximum in the cell cost.
Only joint continuity on the time slab is used. The maximizing time may
be nonunique and need not be chosen continuously. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Glass

variable {T : Type*} [TopologicalSpace T] {H : ℝ} {u a : T → ℝ} {F Y : T → ℝ → ℝ}

private theorem slab_at_parameter
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 H)) (z : T) :
    ContinuousOn (F z) (Icc 0 H) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨mem_univ _,ht⟩)

private theorem slab_at_time
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 H)) {t : ℝ} (ht : t ∈ Icc 0 H) :
    Continuous (fun z => F z t) :=
  hF.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,ht⟩)

theorem cell_max_attains
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 H))
    (hb : ∀ z, u z ∈ Icc 0 H) (z : T) :
    ∃ t ∈ Icc 0 (u z), sSup (F z '' Icc 0 (u z)) = F z t ∧
      ∀ s ∈ Icc 0 (u z), F z s ≤ F z t :=
  runningMass_attains (slab_at_parameter hF z) (hb z)

theorem cell_max_dominates
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 H))
    (hb : ∀ z, u z ∈ Icc 0 H) (z : T) {s : ℝ} (hs : s ∈ Icc 0 (u z)) :
    F z s ≤ sSup (F z '' Icc 0 (u z)) := by
  obtain ⟨t,_,he,hm⟩ := cell_max_attains hF hb z
  rw [he]
  exact hm s hs

theorem cell_max_continuous
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 H))
    (hu : Continuous u) (hb : ∀ z, u z ∈ Icc 0 H) :
    Continuous (fun z => sSup (F z '' Icc 0 (u z))) := by
  let G := fun z t => F z (max 0 (min t (u z)))
  have hG : Continuous (Function.uncurry G) := by
    have hc : Continuous (fun p : T × ℝ => (p.1,max 0 (min p.2 (u p.1)))) :=
      continuous_fst.prodMk (continuous_const.max (continuous_snd.min (hu.comp continuous_fst)))
    refine hF.comp_continuous hc fun p => ⟨mem_univ _,le_max_left _ _,?_⟩
    exact max_le ((hb p.1).1.trans (hb p.1).2) ((min_le_right _ _).trans (hb p.1).2)
  have he (z : T) : F z '' Icc 0 (u z) = G z '' Icc 0 H := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,⟨ht.1,ht.2.trans (hb z).2⟩,by simp [G,min_eq_left ht.2,max_eq_right ht.1]⟩
    · rintro ⟨t,_,rfl⟩
      exact ⟨_,⟨le_max_left _ _,max_le (hb z).1 (min_le_right _ _)⟩,rfl⟩
  simp_rw [he]
  exact (isCompact_Icc (a := (0:ℝ)) (b := H)).continuous_sSup (f := G) hG

/-- The level may vary continuously with the parameters. Both endpoint
hits are allowed, as are nonsmooth strictly decreasing trajectories. -/
theorem cell_hit (hH : 0 ≤ H)
    (hY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 H))
    (hd : ∀ z, StrictAntiOn (Y z) (Icc 0 H)) (ha : Continuous a)
    (hb : ∀ z, a z ∈ Icc (Y z H) (Y z 0)) :
    ∃ u : T → ℝ, Continuous u ∧ ∀ z, u z ∈ Icc 0 H ∧ Y z (u z) = a z ∧
      (∀ t ∈ Icc 0 H, Y z t = a z → t = u z) ∧
      {t ∈ Icc 0 H | a z ≤ Y z t} = Icc 0 (u z) := by
  choose u hu he using fun z =>
    intermediate_value_Icc' hH (slab_at_parameter hY z) (hb z)
  refine ⟨u,?_,fun z => ⟨hu z,he z,?_,?_⟩⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    rw [ContinuousAt,tendsto_order]
    constructor
    · intro t ht
      rcases lt_or_ge t 0 with h|h
      · exact Eventually.of_forall fun w => h.trans_le (hu w).1
      have ht' : t ∈ Icc 0 H := ⟨h,ht.le.trans (hu z).2⟩
      have hlt : a z < Y z t := (he z).symm.trans_lt (hd z ht' (hu z) ht)
      have hv : ∀ᶠ w in 𝓝 z, a w < Y w t :=
        (isOpen_lt ha (slab_at_time hY ht')).mem_nhds hlt
      filter_upwards [hv] with w hw
      exact ((hd w).lt_iff_gt (hu w) ht').mp ((he w).trans_lt hw)
    · intro t ht
      rcases lt_or_ge H t with h|h
      · exact Eventually.of_forall fun w => (hu w).2.trans_lt h
      have ht' : t ∈ Icc 0 H := ⟨(hu z).1.trans ht.le,h⟩
      have hlt : Y z t < a z := (hd z (hu z) ht' ht).trans_eq (he z)
      have hv : ∀ᶠ w in 𝓝 z, Y w t < a w :=
        (isOpen_lt (slab_at_time hY ht') ha).mem_nhds hlt
      filter_upwards [hv] with w hw
      exact ((hd w).lt_iff_gt ht' (hu w)).mp (hw.trans_eq (he w).symm)
  · intro t ht h
    exact (hd z).injOn ht (hu z) (h.trans (he z).symm)
  · ext t
    constructor
    · rintro ⟨ht,h⟩
      exact ⟨ht.1,((hd z).le_iff_ge (hu z) ht).mp ((he z).trans_le h)⟩
    · intro ht
      have ht' : t ∈ Icc 0 H := ⟨ht.1,ht.2.trans (hu z).2⟩
      exact ⟨ht',(he z).symm.trans_le (((hd z).le_iff_ge (hu z) ht').mpr ht.2)⟩

theorem cell_max_until_hit (hH : 0 ≤ H)
    (hY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 H))
    (hd : ∀ z, StrictAntiOn (Y z) (Icc 0 H)) (ha : Continuous a)
    (hb : ∀ z, a z ∈ Icc (Y z H) (Y z 0))
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 H)) :
    Continuous (fun z => sSup (F z '' {t ∈ Icc 0 H | a z ≤ Y z t})) ∧
    ∀ z, ∃ t ∈ {t ∈ Icc 0 H | a z ≤ Y z t},
      sSup (F z '' {t ∈ Icc 0 H | a z ≤ Y z t}) = F z t ∧
      ∀ s ∈ {s ∈ Icc 0 H | a z ≤ Y z s}, F z s ≤ F z t := by
  obtain ⟨u,hu,he⟩ := cell_hit hH hY hd ha hb
  simp_rw [fun z => (he z).2.2.2]
  exact ⟨cell_max_continuous hF hu (fun z => (he z).1),
    cell_max_attains hF (fun z => (he z).1)⟩

/-- The actual finite sum appearing under the maximum in (9.2). The
coefficient derivative is along time only, with the parameters fixed. -/
def cellCostDensity {ι : Type*} [Fintype ι] [LinearOrder ι]
    (m X : T → ℝ → ι → ℝ) (p : T → ℝ → ι → ι → ℝ)
    (φ : ℝ → ℝ) (y w : ℝ) (z : T) (t : ℝ) :=
  ∑ i, ∑ j, if i < j then m z t i * m z t j *
    |deriv (fun s => p z s i j) t| * φ ((X z t i - y)/w) else 0

theorem cell_density_continuous {ι : Type*} [Fintype ι] [LinearOrder ι]
    {m X : T → ℝ → ι → ℝ} {p : T → ℝ → ι → ι → ℝ}
    {φ : ℝ → ℝ} (y w : ℝ)
    (hm : ∀ i, ContinuousOn (fun z : T × ℝ => m z.1 z.2 i) (univ ×ˢ Icc 0 H))
    (hx : ∀ i, ContinuousOn (fun z : T × ℝ => X z.1 z.2 i) (univ ×ˢ Icc 0 H))
    (hp : ∀ i j, ContinuousOn (fun z : T × ℝ => deriv (fun s => p z.1 s i j) z.2)
      (univ ×ˢ Icc 0 H)) (hφ : Continuous φ) :
    ContinuousOn (Function.uncurry (cellCostDensity m X p φ y w)) (univ ×ˢ Icc 0 H) := by
  unfold Function.uncurry cellCostDensity
  refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
  by_cases h : i < j
  · simp only [ite_eq_left h]
    exact (((hm i).mul (hm j)).mul (hp i j).abs).mul
      (hφ.comp_continuousOn (((hx i).sub continuousOn_const).div_const _))
  simp only [ite_eq_right h]
  exact continuousOn_const

end Glass
