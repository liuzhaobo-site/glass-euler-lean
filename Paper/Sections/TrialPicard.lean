import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniformly Lipschitz evolution on a closed time step, including both endpoints.
The right hand side needs no uniform bound on the whole state space. -/

open Set Metric Filter
open scoped NNReal Topology

namespace Glass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b m : ℝ} {f : ℝ → E → E} {K : ℝ≥0}

private theorem picard_step (hab : a ≤ b) (hl : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hs : 2 * (K : ℝ) * (b - a) ≤ 1) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt u (f t (u t)) (Icc a b) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc x)
  have h₀ : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab))
  let L : ℝ≥0 := ⟨2*M, by positivity⟩
  let R : ℝ≥0 := ⟨2*M*(b-a), mul_nonneg L.property (sub_nonneg.mpr hab)⟩
  have h : IsPicardLindelof f (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) x R 0 L K := by
    refine ⟨fun t ht => (hl t ht).lipschitzOnWith, fun y _ => hc y, ?_, ?_⟩
    · intro t ht y hy
      calc
        ‖f t y‖ = dist (f t y) 0 := (dist_zero_right _).symm
        _ ≤ dist (f t y) (f t x) + dist (f t x) 0 := dist_triangle _ _ _
        _ ≤ K * (R : ℝ) + M := by
          rw [dist_zero_right]
          exact add_le_add (((hl t ht).dist_le_mul y x).trans
            (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) K.property)) (hM t ht)
        _ ≤ L := by
          change (K : ℝ) * (2*M*(b-a)) + M ≤ 2*M
          linarith only [mul_le_mul_of_nonneg_right hs h₀]
    · simp only [NNReal.coe_zero, sub_zero, sub_self, max_eq_left (sub_nonneg.mpr hab)]
      exact le_rfl
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [CompleteSpace E] in
private theorem picard_join (ham : a ≤ m) (hmb : m ≤ b) {x : E} {u v : ℝ → E}
    (hx : u a = x) (hu : ∀ t ∈ Icc a m, HasDerivWithinAt u (f t (u t)) (Icc a m) t)
    (he : v m = u m) (hv : ∀ t ∈ Icc m b, HasDerivWithinAt v (f t (v t)) (Icc m b) t) :
    ∃ w : ℝ → E, w a = x ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt w (f t (w t)) (Icc a b) t := by
  let w := fun t => if t ≤ m then u t else v t
  have hw : EqOn w u (Icc a m) := fun _ ht => ite_eq_left ht.2
  have hw' : EqOn w v (Icc m b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact (ite_eq_left le_rfl).trans he.symm
    · exact ite_eq_right h.not_ge
  have h₁ (t) (ht : t ∈ Icc a m) : HasDerivWithinAt w (f t (w t)) (Icc a m) t := by
    rw [hw ht]
    exact (hu t ht).congr_of_mem hw ht
  have h₂ (t) (ht : t ∈ Icc m b) : HasDerivWithinAt w (f t (w t)) (Icc m b) t := by
    rw [hw' ht]
    exact (hv t ht).congr_of_mem hw' ht
  refine ⟨w, (hw (left_mem_Icc.mpr ham)).trans hx, fun t ht => ?_⟩
  rcases lt_trichotomy t m with h | rfl | h
  · apply (h₁ t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))) fun _ hz => ⟨hz.1.1, le_of_lt hz.2⟩
  · rw [← Icc_union_Icc_eq_Icc ham hmb]
    exact (h₁ t ⟨ham, le_rfl⟩).union (h₂ t ⟨le_rfl, hmb⟩)
  · apply (h₂ t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h))) fun _ hz => ⟨le_of_lt hz.2, hz.1.2⟩

private theorem picard_subdivide (hab : a ≤ b) (hl : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (n : ℕ) (hs : 2 * (K : ℝ) * (b - a) ≤ 2^n) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt u (f t (u t)) (Icc a b) t := by
  induction n generalizing a b x with
  | zero => exact picard_step hab hl hc (by simpa using hs) x
  | succ n ih =>
    let c := (a+b)/2
    have ha : a ≤ c := by unfold c; linarith
    have hb : c ≤ b := by unfold c; linarith
    have sl : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hb
    have sr : Icc c b ⊆ Icc a b := Icc_subset_Icc_left ha
    rw [pow_succ] at hs
    obtain ⟨u,hx,hu⟩ := ih ha (fun t ht => hl t (sl ht)) (fun z => (hc z).mono sl)
      (by unfold c; linarith only [hs]) x
    obtain ⟨v,he,hv⟩ := ih hb (fun t ht => hl t (sr ht)) (fun z => (hc z).mono sr)
      (by unfold c; linarith only [hs]) (u c)
    exact picard_join ha hb hx hu he hv

/-- A single solution map on the whole closed step. The Lipschitz estimate in
the initial state is pointwise in time and uniqueness is on the closed step. -/
theorem trial_picard (hab : a ≤ b) (hl : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b)) :
    ∃ Φ : E → ℝ → E, (∀ x, Φ x a = x) ∧
      (∀ x t, t ∈ Icc a b → HasDerivWithinAt (Φ x) (f t (Φ x t)) (Icc a b) t) ∧
      ContinuousOn (Function.uncurry Φ) (univ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, LipschitzWith (Real.exp ((K:ℝ)*(t-a))).toNNReal (fun x => Φ x t)) ∧
      ∀ x (u : ℝ → E), u a = x →
        (∀ t ∈ Icc a b, HasDerivWithinAt u (f t (u t)) (Icc a b) t) →
        EqOn u (Φ x) (Icc a b) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(K:ℝ)*(b-a)) (show (1:ℝ) < 2 by norm_num)
  choose Φ hΦ hd using picard_subdivide hab hl hc n hn.le
  have hh (t) (ht : t ∈ Ico a b) : LipschitzOnWith K (f t) univ :=
    (hl t (Ico_subset_Icc_self ht)).lipschitzOnWith
  have right {u : ℝ → E} (hu : ∀ t ∈ Icc a b,
      HasDerivWithinAt u (f t (u t)) (Icc a b) t) (t) (ht : t ∈ Ico a b) :
      HasDerivWithinAt u (f t (u t)) (Ici t) t :=
    (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hL (t) (ht : t ∈ Icc a b) :
      LipschitzWith (Real.exp ((K:ℝ)*(t-a))).toNNReal (fun x => Φ x t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    exact dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ) hh
      (HasDerivWithinAt.continuousOn (hd x)) (right (hd x)) (fun _ _ => trivial)
      (HasDerivWithinAt.continuousOn (hd y)) (right (hd y)) (fun _ _ => trivial)
      (by rw [hΦ,hΦ]) t ht
  refine ⟨Φ,hΦ,hd,?_,hL,?_⟩
  · apply continuousOn_prod_of_continuousOn_lipschitzOnWith _
      (Real.exp ((K:ℝ)*(b-a))).toNNReal
    · exact fun x _ => HasDerivWithinAt.continuousOn (hd x)
    · intro t ht
      exact ((hL t ht).weaken (Real.toNNReal_mono (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a)) K.property)))).lipschitzOnWith
  · intro x u hx hu
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) hh
      (HasDerivWithinAt.continuousOn hu) (right hu) (fun _ _ => trivial)
      (HasDerivWithinAt.continuousOn (hd x)) (right (hd x)) (fun _ _ => trivial)
      (hx.trans (hΦ x).symm)

end Glass
