import Next.TrackingStage
import Next.LaxGap

open Set Filter
open scoped Topology
namespace Glass

def MiddleGap (γ q S s d v : ℝ) : Prop :=
  let pre := acousticC γ q S
  let post := acousticC γ (q+s) (S+jump γ s)
  3*pre + post < 4*(d*v) ∧ 4*(d*v) < pre + 3*post

theorem shock_stage {γ : ℝ} (hg : 1 < γ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      {x u : ι → ℝ} (K J : Finset ι) (q S s d : ι → ℝ) {V T ε : ℝ},
    Monotone x → (∀ i j, i < j → x i = x j → u i < u j) →
    (∀ i ∈ K, u i = 0 ∨ u i = V) →
    (∀ i ∈ J, 0 < s i ∧ s i ≤ s₀ ∧ (d i = -1 ∨ d i = 1) ∧
      u i = d i * (acousticC γ (q i) (S i)*chi γ (s i))) →
    0 < ε → 0 < T →
    ∃ v : ι → ℝ, (∀ i ∈ K, v i = u i) ∧ (∀ i ∈ J, MiddleGap γ (q i) (S i) (s i) (d i) (v i)) ∧ (∀ i, |v i-u i| < ε) ∧
      (∀ i j, u i < u j → v i < v j) ∧
      ((∀ t ∈ Ioc (0:ℝ) T, StrictMono (frontAt x v t)) ∨
      ∃ t ∈ Ioc (0:ℝ) T, (∀ s ∈ Ioo 0 t, StrictMono (frontAt x v s)) ∧
        Monotone (frontAt x v t) ∧
        (∃ i j, i < j ∧ frontAt x v t i = frontAt x v t j) ∧
        ∀ i j, i < j → frontAt x v t i = frontAt x v t j → i ⋖ j ∧ v j < v i) := by
  obtain ⟨s₀,hs₀,H⟩ := lax_gap hg
  refine ⟨s₀,hs₀,?_⟩
  intro ι _ _ x u K J q S s d V T ε hx hu hk hj he hT
  refine tracking_stage (P := fun v => ∀ i ∈ J,
    MiddleGap γ (q i) (S i) (s i) (d i) (v i)) K hx hu hk ?_ he hT
  refine eventually_all.mpr fun i => ?_
  by_cases hi : i ∈ J
  · obtain ⟨hs,hs',hd,hv⟩ := hj i hi
    obtain ⟨_,hl,hr⟩ := H (q i) (S i) (s i) hs hs'
    have hc : Continuous (fun v : ι → ℝ => 4 * (d i * v i)) := by fun_prop
    have hmid : MiddleGap γ (q i) (S i) (s i) (d i) (u i) := by
      unfold MiddleGap
      rw [hv]
      rcases hd with hd|hd <;> rw [hd] <;> simpa using And.intro hl hr
    filter_upwards [(hc.tendsto u).eventually (lt_mem_nhds hmid.1),
      (hc.tendsto u).eventually (gt_mem_nhds hmid.2)] with v ha hb
    exact fun _ => ⟨ha,hb⟩
  exact Eventually.of_forall fun _ h => (hi h).elim

end Glass

