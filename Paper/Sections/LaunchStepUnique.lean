import Paper.Sections.LaunchStepsODE
import Paper.Sections.TrialGronwall

/-! The same parameter, initial state and launch rule give the same
trajectory even when the dependence on the sampled data is only continuous. -/
open Set Real MeasureTheory Filter
open scoped NNReal
namespace Glass
variable {H : ℝ} {N : ℕ} {P E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ≥0}
  {F : LaunchBatch H N → P → E → ℝ → E → E} {p : P} {u v : ℝ → E}

theorem OnStep.unique {j : LaunchBatch H N}
    (hu : OnStep F j p u) (hv : OnStep F j p v)
    (ha : AbsolutelyContinuousOnInterval u (launchTime j) (launchEnd j))
    (hb : AbsolutelyContinuousOnInterval v (launchTime j) (launchEnd j))
    (hl : ∀ᵐ s ∂volume.restrict (Icc (launchTime j) (launchEnd j)),
      LipschitzWith K (F j p (u (launchTime j)) s))
    (he : u (launchTime j) = v (launchTime j)) :
    EqOn u v (Icc (launchTime j) (launchEnd j)) := by
  unfold OnStep at hu hv
  rw [← he] at hv
  let f := F j p (u (launchTime j))
  have hi : IntegrableOn (fun s => ‖f s (v s) - f s (v s)‖)
      (Icc (launchTime j) (launchEnd j)) := by simp
  intro t ht
  have h := trial_gronwall (f := f) (g := f) ht ha hb hu hv hl hi
  simpa only [he,sub_self,norm_zero,integral_zero,add_zero,zero_mul,norm_le_zero_iff,
    sub_eq_zero] using h

theorem launch_steps_unique (hH : 0 ≤ H) (hw : 0 < meshWidth 0 N)
    (hu : ∀ j, OnStep F j p u) (hv : ∀ j, OnStep F j p v)
    (ha : AbsolutelyContinuousOnInterval u 0 H)
    (hb : AbsolutelyContinuousOnInterval v 0 H)
    (hl : ∀ j, ∀ᵐ s ∂volume.restrict (Icc (launchTime j) (launchEnd j)),
      LipschitzWith K (F j p (u (launchTime j)) s))
    (he : u 0 = v 0) : EqOn u v (Icc 0 H) := by
  have aux (k : ℕ) (hk : k ≤ ⌈H/meshWidth 0 N⌉₊) :
      EqOn u v (Icc 0 (stepEnd H N k)) := by
    induction k with
    | zero =>
      simpa [stepEnd,min_eq_right hH] using he
    | succ k ih =>
      let j : LaunchBatch H N := ⟨k,hk⟩
      have h₀ := (launchTime_mem hw j).1
      have h₁ := (launchEnd_spec hw j).2
      have hsub : uIcc (launchTime j) (launchEnd j) ⊆ uIcc 0 H := by
        rw [uIcc_of_le h₁.1.le,uIcc_of_le hH]
        exact Icc_subset_Icc h₀ h₁.2
      have h := ih (Nat.le_of_succ_le hk)
      rw [show stepEnd H N k = launchTime j from stepEnd_time hw j] at h
      intro t ht
      rcases le_total t (launchTime j) with ht'|ht'
      · exact h ⟨ht.1,ht'⟩
      · exact (hu j).unique (hv j) (ha.mono hsub) (hb.mono hsub) (hl j)
          (h (right_mem_Icc.mpr h₀)) ⟨ht',ht.2⟩
  simpa only [stepEnd_last H hw] using aux _ le_rfl

end Glass
