import Next.BinarySpeed
import Next.NextMeeting
import Next.SpeedWindow

open Set Filter
open scoped Topology
namespace Glass

/-- One stage of tracking, including multiple fronts issued at a single
point. Fixed speeds stay fixed. All prescribed open constraints, including
strict Lax and fan inequalities, survive the perturbation. -/
theorem tracking_stage {ι : Type*} [Fintype ι] [LinearOrder ι]
    {x u : ι → ℝ} (K : Finset ι) {V T ε : ℝ} {P : (ι → ℝ) → Prop}
    (hx : Monotone x) (hu : ∀ i j, i < j → x i = x j → u i < u j)
    (hk : ∀ i ∈ K, u i = 0 ∨ u i = V)
    (hp : ∀ᶠ v in 𝓝 u, P v) (he : 0 < ε) (hT : 0 < T) :
    ∃ v : ι → ℝ, (∀ i ∈ K, v i = u i) ∧ P v ∧ (∀ i, |v i-u i| < ε) ∧
      (∀ i j, u i < u j → v i < v j) ∧
      ((∀ t ∈ Ioc (0:ℝ) T, StrictMono (frontAt x v t)) ∨
      ∃ t ∈ Ioc (0:ℝ) T, (∀ s ∈ Ioo 0 t, StrictMono (frontAt x v s)) ∧
        Monotone (frontAt x v t) ∧
        (∃ i j, i < j ∧ frontAt x v t i = frontAt x v t j) ∧
        ∀ i j, i < j → frontAt x v t i = frontAt x v t j → i ⋖ j ∧ v j < v i) := by
  obtain ⟨δ,hd,h⟩ := speed_window u hp he
  have hx' : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → x i = x j → u i ≠ u j := by
    intro i _ j _ hij heq
    rcases hij.lt_or_gt with hh|hh
    · exact (hu i j hh heq).ne
    · exact (hu j i hh heq.symm).ne'
  obtain ⟨v,hf,hw,_,ht⟩ := binary_speed_shared x u (fun i => u i - δ) (fun i => u i + δ)
    K V hx' hk (by intro i _; linarith)
  have hb (i : ι) : |v i-u i| < δ := by
    by_cases hi : i ∈ K
    · simpa [hf i hi] using hd
    obtain ⟨a,b⟩ := hw i hi
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hP,hε,ho⟩ := h v hb
  refine ⟨v,hf,hP,hε,ho,next_meeting hx (fun i j h₁ h₂ => ho i j (hu i j h₁ h₂)) ?_ hT⟩
  intro t h₀ i j k hij hjk
  exact ht i j k hij.ne hjk.ne (hij.trans hjk).ne t h₀

end Glass

