import Next.JoinLine
import Next.CutoffExtend

/-! Gluing near one point does not require global smoothness on either side. -/
open Filter Set
open scoped Topology
namespace Glass.Tilt

private theorem extend_join_side {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 1 f a) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ F =ᶠ[𝓝 a] f := by
  obtain ⟨F,hF,_,he⟩ := cutoff_extend_near (f := f) (K := {a}) isCompact_singleton
    (by simpa using hf)
  exact ⟨F,hF,he a (mem_singleton a)⟩

theorem join_line_at {f g : ℝ → ℝ} {a x : ℝ}
    (hf : x ≤ a → ContDiffAt ℝ 1 f x) (hg : a ≤ x → ContDiffAt ℝ 1 g x)
    (hv : f a = g a) (hd : deriv f a = deriv g a) :
    ContDiffAt ℝ 1 (fun y => if y ≤ a then f y else g y) x ∧
    deriv (fun y => if y ≤ a then f y else g y) x =
      if x ≤ a then deriv f x else deriv g x := by
  rcases lt_trichotomy x a with h|h|h
  · have he : (fun y => if y ≤ a then f y else g y) =ᶠ[𝓝 x] f := by
      filter_upwards [gt_mem_nhds h] with y hy using ite_eq_left (show y < a from hy).le
    exact ⟨(hf h.le).congr_of_eventuallyEq he,by rw [he.deriv_eq,ite_eq_left h.le]⟩
  · subst a
    obtain ⟨F,hF,hf'⟩ := extend_join_side (hf le_rfl)
    obtain ⟨G,hG,hg'⟩ := extend_join_side (hg le_rfl)
    have hv' := hf'.eq_of_nhds.trans (hv.trans hg'.eq_of_nhds.symm)
    have hd' := hf'.deriv_eq.trans (hd.trans hg'.deriv_eq.symm)
    have he : (fun y => if y ≤ x then f y else g y) =ᶠ[𝓝 x]
        (fun y => if y ≤ x then F y else G y) := by
      filter_upwards [hf',hg'] with y hy hz
      simp only [hy,hz]
    obtain ⟨hc,hj⟩ := join_line (f := F) (g := G) (a := x)
      (fun _ _ => hF.contDiffAt) (fun _ _ => hG.contDiffAt) hv' hd'
    refine ⟨hc.contDiffAt.congr_of_eventuallyEq he,he.deriv_eq.trans ?_⟩
    simp only [hj x, ite_eq_left le_rfl, hf'.deriv_eq]
  · have he : (fun y => if y ≤ a then f y else g y) =ᶠ[𝓝 x] g := by
      filter_upwards [lt_mem_nhds h] with y hy using ite_eq_right (show a < y from hy).not_ge
    exact ⟨(hg h.le).congr_of_eventuallyEq he,by rw [he.deriv_eq,ite_eq_right h.not_ge]⟩

end Glass.Tilt
