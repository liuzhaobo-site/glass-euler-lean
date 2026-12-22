import Next.PairSign
import Next.TailDerivative

/-! §6.2. A common first derivative bound at fixed resolution on the initial line. -/
open scoped ContDiff
namespace Glass.ForwardGrid

theorem Ready.line_bound {n : ℕ} {c b R γ : ℝ} {G : ForwardGrid n c b} {a : G.Input}
    (h : G.Ready R a) (hg : 1 < γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, deriv (fun y => (outgoingPair hg (a.param y)).2) x ≤ B ∧
      |deriv (fun y => a.S y-a.z) x| ≤ B := by
  let F := fun x => triple (outgoingPair hg (a.param x)).1
    (outgoingPair hg (a.param x)).2 (a.S x-a.z)
  have hp : ContDiff ℝ ∞ a.param :=
    contDiff_const.prodMk ((middleInterp_smooth (G.u a.x)).prodMk (h.2.1.sub contDiff_const))
  have ho := (outgoing_smooth hg).comp hp
  have hf : ContDiff ℝ ∞ F := by
    apply (contDiff_piLp _).mpr
    intro i
    fin_cases i
    · exact ho.fst
    · exact ho.snd
    · exact h.2.1.sub contDiff_const
  have hl (x : ℝ) (hx : x ≤ -1/4) : F x = F (-1/4) := by
    have ht : -1/4 ≤ (3/4)/(n+1:ℝ) :=
      le_trans (by norm_num : (-1:ℝ)/4 ≤ 0) (by positivity)
    unfold F Input.param
    rw [middleInterp_left _ (hx.trans ht),middleInterp_left _ ht,h.2.2.2.1 x hx]
  have hr (x : ℝ) (hx : 5/4 ≤ x) : F x = F (5/4) := by
    have ht : ((n:ℝ)+1/4)/(n+1:ℝ) ≤ 5/4 := by
      apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    unfold F Input.param
    rw [middleInterp_right _ (ht.trans hx),middleInterp_right _ ht,h.2.2.2.2.1 x hx]
  obtain ⟨M,hM⟩ := tail_deriv_bound hf hl hr
  refine ⟨max M 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun x => ?_⟩
  have hi (i : Fin 3) : |deriv (fun y => F y i) x| ≤ max M 1 := by
    have hd : deriv (fun y => F y i) x = deriv F x i :=
      ((EuclideanSpace.proj i : State →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
        (hf.differentiable (by simp) x).hasDerivAt).deriv
    rw [hd,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (deriv F x) i).trans ((hM x).trans (le_max_left _ _))
  exact ⟨(le_abs_self _).trans (hi 1),hi 2⟩

end Glass.ForwardGrid
