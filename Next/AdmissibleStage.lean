import Next.ShockStage
import Next.PositiveOrder

open Set Filter
open scoped Topology
namespace Glass

/-- Move positive fronts into their open characteristic intervals, preserving
all strict velocity orders, before choosing a perturbation for binary meetings. -/
theorem admissible_stage {γ : ℝ} (hg : 1 < γ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      {x u : ι → ℝ} (K J F : Finset ι) (q S s d lower : ι → ℝ) {V T ε : ℝ},
    Monotone x → (∀ i j, i < j → x i = x j → u i < u j) →
    (∀ i ∈ K, u i = 0 ∨ u i = V) →
    (∀ i ∈ J, 0 < s i ∧ s i ≤ s₀ ∧ (d i = -1 ∨ d i = 1) ∧
      u i = d i * (acousticC γ (q i) (S i)*chi γ (s i))) →
    (∀ i ∈ F, i ∉ K ∧ i ∉ J ∧ lower i < u i) →
    0 < ε → 0 < T →
    ∃ v : ι → ℝ, (∀ i ∈ K, v i = u i) ∧ (∀ i ∈ J, MiddleGap γ (q i) (S i) (s i) (d i) (v i)) ∧
      (∀ i ∈ F, lower i < v i ∧ v i < u i) ∧
      (∀ i, |v i-u i| < ε) ∧ (∀ i j, u i < u j → v i < v j) ∧
      ((∀ t ∈ Ioc (0:ℝ) T, StrictMono (frontAt x v t)) ∨
      ∃ t ∈ Ioc (0:ℝ) T, (∀ s ∈ Ioo 0 t, StrictMono (frontAt x v s)) ∧
        Monotone (frontAt x v t) ∧
        (∃ i j, i < j ∧ frontAt x v t i = frontAt x v t j) ∧
        ∀ i j, i < j → frontAt x v t i = frontAt x v t j → i ⋖ j ∧ v j < v i) := by
  obtain ⟨s₀,hs₀,H⟩ := shock_stage hg
  refine ⟨s₀,hs₀,?_⟩
  intro ι _ _ x u K J F q S s d lower V T ε hx hu hk hj hf he hT
  obtain ⟨δ,hδ,hwin⟩ := speed_window u (P := fun _ => True)
    (Eventually.of_forall fun _ => trivial) (half_pos he)
  have hi (i : ι) : ∃ z : ℝ, |z-u i| < δ ∧ (i ∈ F → lower i < z ∧ z < u i) ∧
      (i ∉ F → z = u i) := by
    by_cases h : i ∈ F
    · obtain ⟨z,hz,hz'⟩ := exists_between (max_lt (hf i h).2.2 (sub_lt_self (u i) hδ))
      obtain ⟨ha,hb⟩ := max_lt_iff.mp hz
      refine ⟨z,?_,fun _ => ⟨ha,hz'⟩,fun hn => (hn h).elim⟩
      rw [abs_of_neg (sub_neg.mpr hz')]
      linarith only [hb]
    · exact ⟨u i,by simpa using hδ,fun hy => (h hy).elim,fun _ => rfl⟩
  choose w hw hf' hw' using hi
  obtain ⟨_,hε₁,ho⟩ := hwin w hw
  have hK (i : ι) (hi : i ∈ K) : w i = u i := hw' i fun h => (hf i h).1 hi
  have hJ (i : ι) (hi : i ∈ J) : w i = u i := hw' i fun h => (hf i h).2.1 hi
  have hp : ∀ᶠ v in 𝓝 w, ∀ i ∈ F, lower i < v i ∧ v i < u i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ F
    · have ht := (continuous_apply i : Continuous (fun v : ι → ℝ => v i)).tendsto w
      filter_upwards [ht.eventually (lt_mem_nhds (hf' i hi).1),
        ht.eventually (gt_mem_nhds (hf' i hi).2)] with v ha hb
      exact fun _ => ⟨ha,hb⟩
    exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨η,hη,hwin'⟩ := speed_window w hp (half_pos he)
  obtain ⟨v,hv,hgap,hnear,ho',hnext⟩ := H (x:=x) (u:=w) (V:=V) K J q S s d hx
    (fun i j h h' => ho i j (hu i j h h'))
    (fun i hi => by rw [hK i hi]; exact hk i hi)
    (fun i hi => by rw [hJ i hi]; exact hj i hi) hη hT
  obtain ⟨hfan,hε₂,_⟩ := hwin' v hnear
  refine ⟨v,fun i hi => (hv i hi).trans (hK i hi),hgap,hfan,?_,
    fun i j h => ho' i j (ho i j h),hnext⟩
  intro i
  exact (abs_sub_le (v i) (w i) (u i)).trans_lt ((add_lt_add (hε₂ i) (hε₁ i)).trans_eq
    (add_halves ε))

end Glass
