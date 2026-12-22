import Paper.Sections.SystemControl

/-! Uniform control on every initial time interval. To apply the fixed-horizon
theorem after the stopping time, keep the slice and its generators fixed and
set all speeds to zero. This extends TrialSystem only, with no trajectory claim. -/
open Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H T V J : ℝ} {p : State}

theorem ac_freeze {E : Type*} [PseudoMetricSpace E] {A : ℝ → E}
    (ha : AbsolutelyContinuousOnInterval A 0 T) (hT : T ∈ Icc 0 H) :
    AbsolutelyContinuousOnInterval (fun t => A (min t T)) 0 H := by
  rw [absolutelyContinuousOnInterval_iff] at ha ⊢
  intro ε hε
  obtain ⟨δ,hd,hδ⟩ := ha ε hε
  refine ⟨δ,hd,?_⟩
  rintro ⟨n,I⟩ hI hlen
  let F := fun i => (min (I i).1 T,min (I i).2 T)
  have hm {x : ℝ} (hx : x ∈ uIcc 0 H) : min x T ∈ uIcc 0 T := by
    rw [uIcc_of_le (hT.1.trans hT.2)] at hx
    rw [uIcc_of_le hT.1]
    exact ⟨le_min hx.1 hT.1,min_le_right _ _⟩
  have hs (i : ℕ) : uIoc (F i).1 (F i).2 ⊆ uIoc (I i).1 (I i).2 := by
    intro x hx
    simp only [uIoc,F,mem_Ioc] at hx ⊢
    grind
  apply hδ (n,F)
  · refine ⟨fun i hi => ⟨hm (hI.1 i hi).1,hm (hI.1 i hi).2⟩,?_⟩
    exact fun i hi j hj hij => (hI.2 hi hj hij).mono (hs i) (hs j)
  · refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hlen
    simpa [F] using (LipschitzWith.id.min_const T).dist_le_mul (I i).1 (I i).2

theorem TrialSystem.extend {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix}
    {q : ℝ → ι → ℝ → ℝ} {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix}
    (sys : TrialSystem γ T V J p U A q c R) (hT : T ∈ Icc 0 H) :
    ∃ (U' : Path) (A' : ℝ → GasMatrix) (q' : ℝ → ι → ℝ → ℝ)
        (c' : ℝ → ι → ℝ) (R' : ℝ → ι → GasMatrix),
      TrialSystem γ H V J p U' A' q' c' R' ∧
      ∀ t ∈ Icc 0 T, U' t = U t ∧ q' t = q t ∧ R' t = R t := by
  let A' := fun t => A (min t T)
  let c' := fun t => if t ≤ T then c t else 0
  have hm (t : ℝ) (ht : t ∈ Icc 0 H) : min t T ∈ Icc 0 T :=
    ⟨le_min ht.1 hT.1,min_le_right _ _⟩
  refine ⟨fun t => U (min t T),A',fun t => q (min t T),c',fun t => R (min t T),
    ⟨fun t ht => sys.physical _ (hm t ht),fun t ht => sys.density _ (hm t ht),?_,?_,
      fun t ht => sys.mass _ (hm t ht),fun t ht => sys.stationary _ (hm t ht),
      fun t ht => sys.mean _ (hm t ht),?_,ac_freeze sys.ac hT,?_,
      fun t ht => sys.spatial _ (hm t ht)⟩,?_⟩
  · intro t ht i
    by_cases h : t ≤ T
    · simpa [c',h] using sys.speed t ⟨ht.1,h⟩ i
    · norm_num [c',h]
  · intro t ht i
    rcases sys.label _ (hm t ht) i with ⟨he,hc⟩|he
    · refine Or.inl ⟨he,?_⟩
      by_cases h : t ≤ T
      · simpa [c',h,min_eq_left h] using hc
      · simp [c',h]
    · exact Or.inr he
  · simpa [A',min_eq_left hT.1] using sys.start
  · apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp sys.evolution,
      volume.ae_ne T] with t he hne ht
    rcases lt_or_gt_of_ne hne with h|h
    · have heq : A' =ᶠ[𝓝 t] A := by
        filter_upwards [gt_mem_nhds h] with u hu
        exact congrArg A (min_eq_left (le_of_lt hu))
      rw [heq.deriv_eq,he ⟨ht.1,h.le⟩]
      simp only [c',ite_eq_left h.le,min_eq_left h.le]
    · have heq : A' =ᶠ[𝓝 t] (fun _ => A T) := by
        filter_upwards [lt_mem_nhds h] with u hu
        exact congrArg A (min_eq_right (le_of_lt hu))
      rw [heq.deriv_eq]
      simp [c',not_le.mpr h,mixPhi]
  · intro t ht
    simp only [min_eq_left ht.2,and_self]

theorem system_control_prefix (hg : 1 < γ) (hp : p 1 = 0) (hH : 0 ≤ H) :
    let h := stateMatrix γ p 0 0
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Icc (0:ℝ) δ, ∀ T ∈ Icc 0 H,
    ∀ {ι : Type} [Fintype ι] {U : Path} {A : ℝ → GasMatrix} {q : ℝ → ι → ℝ → ℝ}
        {c : ℝ → ι → ℝ} {R : ℝ → ι → GasMatrix} {J : ℝ}, TrialSystem γ T V J p U A q c R →
    ∀ t ∈ Icc 0 T, ColumnControl γ V h (fun x => stateMatrix γ (U t x)) ∧
      ∀ x, stateMatrix γ (U t x) 0 0 ∈ Icc (h/2) (2*h) := by
  obtain ⟨δ,hd,hδ⟩ := system_control hg hp hH
  refine ⟨δ,hd,?_⟩
  intro V hV T hT ι inst U A q c R J sys t ht
  obtain ⟨_,_,_,_,_,sys',he⟩ := sys.extend hT
  have hc := hδ V hV sys' t (Icc_subset_Icc_right hT.2 ht)
  rwa [(he t ht).1] at hc

end Glass
