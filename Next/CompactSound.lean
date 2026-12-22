import Next.TiltStrict

/-! §6.2. Bounds on the sound speed and positive denominators on a
compact set of physical states. -/
open Real Set
namespace Glass

theorem eulerSound_eq_acoustic {γ : ℝ} (hg : 1 < γ) {u : State} (hp : Physical γ u) :
    EulerSound γ u = acousticC γ (log (pressure γ u)) (entropy γ u) := by
  have ht : gasTau γ (log (pressure γ u)) (entropy γ u) = u 0 :=
    gasTau_of_physical hg hp.2 hp.1
  rw [EulerSound,acousticC_eq hg,ht,exp_log hp.2]

theorem compact_sound {γ : ℝ} (hg : 1 < γ) {K : Set State}
    (hk : IsCompact K) (hp : ∀ u ∈ K, Physical γ u) :
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ K,
      EulerSound γ u ≤ M ∧ 1 / EulerSound γ u ≤ M ∧ 1 / pressure γ u ≤ M := by
  have hP : ContinuousOn (pressure γ) K :=
    (pressure_smooth γ).continuousOn.mono (fun u hu => hp u hu)
  have hτ : ContinuousOn (fun u : State => u 0) K :=
    (EuclideanSpace.proj 0 : State →L[ℝ] ℝ).continuous.continuousOn
  have hc : ContinuousOn (EulerSound γ) K :=
    ((continuousOn_const.mul hP).div hτ fun u hu => (hp u hu).1.ne').sqrt
  have hpos (u) (hu : u ∈ K) : 0 < EulerSound γ u := by
    rw [eulerSound_eq_acoustic hg (hp u hu)]
    exact acousticC_pos hg _ _
  have h : ContinuousOn (fun u => max (EulerSound γ u)
      (max (1 / EulerSound γ u) (1 / pressure γ u))) K :=
    hc.sup ((continuousOn_const.div hc (fun u hu => (hpos u hu).ne')).sup
      (continuousOn_const.div hP (fun u hu => (hp u hu).2.ne')))
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn h
  refine ⟨|B|+1,by positivity,?_⟩
  intro u hu
  have hle := (le_abs_self _).trans ((hB u hu).trans
    ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)))
  simpa only [max_le_iff] using hle

end Glass
