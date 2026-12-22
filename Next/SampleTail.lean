import Next.SampleLimit
import Next.SampleStep

open Set Filter MeasureTheory
open scoped Topology
namespace Glass

variable {E : Type*}

/-- A mesh approximation with the exterior datum also assigned at both endpoints. -/
noncomputable def stepTail (f : ℝ → E) (p : E) (n : ℕ) (x : ℝ) :=
  if x ∈ Ioo (0:ℝ) 1 then f (sampleAt n x) else p

theorem stepTail_finite (f : ℝ → E) (p : E) (n : ℕ) :
    Set.Finite (Set.range (stepTail f p n)) := by
  apply (((sampleAt_finite n).image f).insert p).subset
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · rw [stepTail,ite_eq_left hx]
    exact Or.inr ⟨_,⟨x,hx,rfl⟩,rfl⟩
  · rw [stepTail,ite_eq_right hx]
    exact mem_insert _ _

variable [NormedAddCommGroup E]

theorem stepTail_stronglyMeasurable (f : ℝ → E) (p : E) (n : ℕ) :
    StronglyMeasurable (stepTail f p n) :=
  StronglyMeasurable.ite (p := fun x : ℝ => x ∈ Ioo (0:ℝ) 1)
    measurableSet_Ioo (sample_stronglyMeasurable f n) stronglyMeasurable_const

/-- Any finite test partition meets the interior only between two exterior
tails. Adding an interior point handles partitions missing the interval. -/
theorem tail_variation {g : ℝ → E} {p : E} {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (ht : ∀ x ∉ Ioo (0:ℝ) 1, g x = p) (hb : ∀ x, ‖g x - p‖ ≤ B)
    (hv : eVariationOn g (Ioo 0 1) ≤ ENNReal.ofReal V) :
    eVariationOn g univ ≤ ENNReal.ofReal (2*B+V) := by
  have h₀ (x : ℝ) (hx : x ∈ Iic (0:ℝ)) : g x = p := ht x fun h => h.1.not_ge hx
  have h₁ (x : ℝ) (hx : x ∈ Ici (1:ℝ)) : g x = p := ht x fun h => h.2.not_ge hx
  have e₀ : eVariationOn g (Iic 0) = 0 := (eVariationOn.eq_zero_iff _).mpr
    fun x hx y hy => by rw [h₀ x hx,h₀ y hy,edist_self]
  have e₁ : eVariationOn g (Ici 1) = 0 := (eVariationOn.eq_zero_iff _).mpr
    fun x hx y hy => by rw [h₁ x hx,h₁ y hy,edist_self]
  refine iSup_le fun ⟨n,⟨u,hu,_⟩⟩ => ?_
  let s := insert (1/2:ℝ) ((u '' Iic n) ∩ Ioo 0 1)
  have hs : s ⊆ Ioo (0:ℝ) 1 := by
    rintro x (rfl | hx)
    · exact ⟨by norm_num, by norm_num⟩
    · exact hx.2
  have hf : s.Finite := (((finite_Iic n).image u).inter_of_left _).insert _
  obtain ⟨a,ha⟩ := hf.isCompact.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b,hb'⟩ := hf.isCompact.exists_isGreatest (insert_nonempty _ _)
  have hm : IsGreatest (Iic 0 ∪ s) b := by
    refine ⟨Or.inr hb'.1, ?_⟩
    rintro x (hx | hx)
    · exact (show x ≤ 0 from hx).trans (hs hb'.1).1.le
    · exact hb'.2 hx
  have hsub : u '' Iic n ⊆ (Iic 0 ∪ s) ∪ Ici 1 := by
    intro x hx
    rcases le_or_gt x 0 with h|h
    · exact Or.inl (Or.inl h)
    rcases le_or_gt 1 x with k|k
    · exact Or.inr k
    exact Or.inl (Or.inr (Or.inr ⟨hx,h,k⟩))
  refine le_trans ?_ ((eVariationOn.mono g hsub).trans ?_)
  · rw [eVariationOn.image_range_of_monotone g hu]
    exact Finset.sum_le_sum fun i _ => (edist_comm _ _).le
  · have ha₀ : IsGreatest (Iic (0:ℝ)) 0 := ⟨self_mem_Iic,fun _ h => h⟩
    have hb₁ : IsLeast (Ici (1:ℝ)) 1 := ⟨self_mem_Ici,fun _ h => h⟩
    rw [eVariationOn.union' g hm hb₁ (hs hb'.1).2.le,
      eVariationOn.union' g ha₀ ha (hs ha.1).1.le, e₀,e₁,zero_add,add_zero,
      h₀ 0 self_mem_Iic,h₁ 1 self_mem_Ici,edist_comm p,edist_dist,edist_dist,
      dist_eq_norm_sub,dist_eq_norm_sub,
      show 2*B+V = B+V+B from by linarith,
      ENNReal.ofReal_add (add_nonneg hB hV) hB,ENNReal.ofReal_add hB hV]
    exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (hb a))
      ((eVariationOn.mono _ hs).trans hv)) (ENNReal.ofReal_le_ofReal (hb b))

theorem stepTail_budget {f : ℝ → E} {p : E} {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, ‖f x - p‖ ≤ B)
    (hv : eVariationOn f (Ioo 0 1) ≤ ENNReal.ofReal V) (n : ℕ) :
    (∀ x, ‖stepTail f p n x - p‖ ≤ B) ∧
    eVariationOn (stepTail f p n) univ ≤ ENNReal.ofReal (2*B+V) := by
  have h (x : ℝ) : ‖stepTail f p n x - p‖ ≤ B := by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [stepTail,ite_eq_left hx]
      exact hb _ (sampleAt_mem n hx)
    · rwa [stepTail,ite_eq_right hx,sub_self,norm_zero]
  refine ⟨h,tail_variation hB hV (fun x hx => ite_eq_right hx) h ?_⟩
  have he : EqOn (stepTail f p n) (f ∘ sampleAt n) (Ioo 0 1) :=
    fun _ hx => ite_eq_left hx
  exact (eVariationOn.congr he).le.trans ((sampleAt_variation n f).trans hv)

theorem stepTail_limit [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} (hf : BoundedVariationOn f (Ioo 0 1)) (p : E) :
    Tendsto (fun n => ∫ x in Ioo (0:ℝ) 1, ‖stepTail f p n x - f x‖) atTop (𝓝 0) := by
  refine (sample_limit hf).congr' (Eventually.of_forall fun n => ?_)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change ‖f (sampleAt n x) - f x‖ = ‖stepTail f p n x - f x‖
  rw [stepTail,ite_eq_left hx]

end Glass
