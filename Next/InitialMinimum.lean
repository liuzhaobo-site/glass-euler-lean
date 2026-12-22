import Next.BehindRegion

open Set Real
namespace Glass.Tilt

/-- The common lower bound of the two time derivatives on the initial
segment is attained, including when the minimizer is an endpoint. -/
theorem initial_minimum {γ d r : ℝ} {q v : Plane → ℝ} {S : ℝ → ℝ}
    (hg : 1 < γ) (hr : 0 < r) (hd : r < d)
    (he : ∀ p ∈ strip 1 1 4 8 d r,
      SmoothAt γ q v S p ∧ ContDiffAt ℝ 1 v (p.2,p.1)) :
    let W := fun i x t => deriv (fun y => Z γ q v S i (x,y)) t
    ∃ m : ℝ, (∃ i, ∃ x ≤ 1, 4-d*(x-1) ≤ 8-r*(x-1) ∧ W i x (4-d*(x-1)) = m) ∧
      ∀ i, ∀ x ≤ 1, 4-d*(x-1) ≤ 8-r*(x-1) → m ≤ W i x (4-d*(x-1)) := by
  intro W
  let I := Prod.fst '' strip 1 1 4 8 d r
  have hI : IsCompact I := (strip_compact 1 1 4 8 hr hd).image continuous_fst
  have hiff (x : ℝ) : x ∈ I ↔ x ≤ 1 ∧ 4-d*(x-1) ≤ 8-r*(x-1) := by
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.1,hp.2.1.trans hp.2.2⟩
    · rintro ⟨hx,ht⟩
      exact ⟨(x,4-d*(x-1)),⟨hx,le_rfl,ht⟩,rfl⟩
  have hne : I.Nonempty := ⟨1,(hiff 1).mpr ⟨le_rfl,by norm_num⟩⟩
  let L := fun x : ℝ => (x,4-d*(x-1))
  have hL : Continuous L := by unfold L; fun_prop
  have hz (i : Bool) (x : ℝ) (hx : x ∈ I) : ContDiffAt ℝ 1 (Z γ q v S i) (L x) := by
    obtain ⟨hx',ht⟩ := (hiff x).mp hx
    obtain ⟨⟨_,hq,hS⟩,hv⟩ := he (L x) ⟨hx',le_rfl,ht⟩
    have hq' := hq.comp (f := fun p : Plane => (p.2,p.1)) (L x) (by fun_prop)
    have hv' := hv.comp (f := fun p : Plane => (p.2,p.1)) (L x) (by fun_prop)
    have hs' := hS.comp (f := Prod.fst) (L x) contDiffAt_fst
    unfold Z
    simp only [zInvariant_eq hg,zGap,gasH]
    exact hv'.add (contDiffAt_const.mul (((contDiffAt_const.mul hq').add
      (contDiffAt_const.mul hs')).exp.div_const _))
  let F := fun i x => W i x (4-d*(x-1))
  have hc (i : Bool) : ContinuousOn (F i) I := by
    have hdF : ContinuousOn (fun x => fderiv ℝ (Z γ q v S i) (L x) (0,1)) I := by
      intro x hx
      exact ((((hz i x hx).continuousAt_fderiv one_ne_zero).comp
        hL.continuousAt).clm_apply continuousAt_const).continuousWithinAt
    apply hdF.congr
    intro x hx
    have hy : HasDerivAt (fun t : ℝ => (x,t)) (0,1) (4-d*(x-1)) :=
      (hasDerivAt_const _ x).prodMk (hasDerivAt_id' _)
    exact (((hz i x hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (x,t)) (4-d*(x-1)) hy).deriv
  choose a ha hmin using fun i => hI.exists_isMinOn hne (hc i)
  let m := min (F true (a true)) (F false (a false))
  refine ⟨m,?_,?_⟩
  · obtain ⟨i,hi⟩ : ∃ i, F i (a i) = m := by
      rcases le_total (F true (a true)) (F false (a false)) with h|h
      · exact ⟨true,(min_eq_left h).symm⟩
      · exact ⟨false,(min_eq_right h).symm⟩
    obtain ⟨hx,ht⟩ := (hiff _).mp (ha i)
    exact ⟨i,a i,hx,ht,hi⟩
  · intro i x hx ht
    refine le_trans ?_ (hmin i ((hiff x).mpr ⟨hx,ht⟩))
    cases i
    · exact min_le_right _ _
    · exact min_le_left _ _

end Glass.Tilt
