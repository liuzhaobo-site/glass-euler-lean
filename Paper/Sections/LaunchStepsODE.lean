import Paper.Sections.LaunchTable
import Paper.Sections.JoinSteps

/-! §§8.1, 8.4. Each launch step samples the state produced at its left
endpoint. A short last step is allowed. -/
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
namespace Glass
variable {H : ℝ} {N : ℕ} {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def stepEnd (H : ℝ) (N k : ℕ) := min H ((k:ℝ) * meshWidth 0 N)

def launchEnd (j : LaunchBatch H N) := stepEnd H N (j.val+1)

theorem stepEnd_mono (H : ℝ) (hw : 0 < meshWidth 0 N) : Monotone (stepEnd H N) := by
  intro i j hij
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hw.le)

theorem stepEnd_last (H : ℝ) (hw : 0 < meshWidth 0 N) :
    stepEnd H N ⌈H/meshWidth 0 N⌉₊ = H :=
  min_eq_left ((div_le_iff₀ hw).mp (Nat.le_ceil _))

theorem stepEnd_time (hw : 0 < meshWidth 0 N) (j : LaunchBatch H N) :
    stepEnd H N j.val = launchTime j :=
  min_eq_right (launchTime_mem hw j).2.le

theorem launchEnd_spec (hw : 0 < meshWidth 0 N) (j : LaunchBatch H N) :
    launchEnd j = min H (launchTime j + meshWidth 0 N) ∧
    launchTime j < launchEnd j ∧ launchEnd j ≤ H := by
  have he : launchEnd j = min H (launchTime j + meshWidth 0 N) := by
    simp [launchEnd,stepEnd,launchTime,add_mul]
  rw [he]
  exact ⟨rfl,lt_min (launchTime_mem hw j).2 (lt_add_of_pos_right _ hw),min_le_left _ _⟩

def OnStep (F : LaunchBatch H N → P → E → ℝ → E → E)
    (j : LaunchBatch H N) (p : P) (u : ℝ → E) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc (launchTime j) (launchEnd j)),
    HasDerivAt u (F j p (u (launchTime j)) s (u s)) s

variable {F : LaunchBatch H N → P → E → ℝ → E → E}

theorem OnStep.congr {j : LaunchBatch H N} {p : P} {u v : ℝ → E}
    (h : OnStep F j p u) (hw : 0 < meshWidth 0 N)
    (he : EqOn v u (Icc (launchTime j) (launchEnd j))) : OnStep F j p v := by
  have h₀ := he (left_mem_Icc.mpr (launchEnd_spec hw j).2.1.le)
  filter_upwards [join_deriv_ae (d := fun s => F j p (u (launchTime j)) s (u s)) he h,
    ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [h₀,he hmem]
  exact ht

theorem launch_steps (hH : 0 ≤ H) (hw : 0 < meshWidth 0 N)
    (hs : ∀ j : LaunchBatch H N, ∀ y : P → E, Continuous y →
      ∃ v : P → ℝ → E, (∀ p, v p (launchTime j) = y p) ∧
        ContinuousOn (Function.uncurry v) (univ ×ˢ Icc (launchTime j) (launchEnd j)) ∧
        (∀ p, ∃ L, LipschitzOnWith L (v p) (Icc (launchTime j) (launchEnd j))) ∧
        ∀ p, OnStep F j p (v p))
    {x : P → E} (hx : Continuous x) :
    ∃ u : P → ℝ → E, (∀ p, u p 0 = x p) ∧
      ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 H) ∧
      (∀ p, ∃ L, LipschitzOnWith L (u p) (Icc 0 H)) ∧
      ∀ j p, OnStep F j p (u p) := by
  have aux (k : ℕ) (hk : k ≤ ⌈H/meshWidth 0 N⌉₊) :
      ∃ u : P → ℝ → E, (∀ p, u p 0 = x p) ∧
        ContinuousOn (Function.uncurry u) (univ ×ˢ Icc 0 (stepEnd H N k)) ∧
        (∀ p, ∃ L, LipschitzOnWith L (u p) (Icc 0 (stepEnd H N k))) ∧
        ∀ j : LaunchBatch H N, j.val < k → ∀ p, OnStep F j p (u p) := by
    induction k with
    | zero =>
      exact ⟨fun p _ => x p,fun _ => rfl,(hx.comp continuous_fst).continuousOn,
        fun _ => ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
      let j : LaunchBatch H N := ⟨k,hk⟩
      have ha := (launchTime_mem hw j).1
      have hb := (launchEnd_spec hw j).2.1.le
      have he : stepEnd H N k = launchTime j := stepEnd_time hw j
      obtain ⟨u,h₀,hu,hl,hd⟩ := ih (Nat.le_of_succ_le hk)
      rw [he] at hu hl
      have hy : Continuous (fun p => u p (launchTime j)) :=
        hu.comp_continuous (continuous_id.prodMk continuous_const)
          (fun _ => ⟨mem_univ _,right_mem_Icc.mpr ha⟩)
      obtain ⟨v,hv₀,hv,hr,hf⟩ := hs j _ hy
      obtain ⟨w,hc,hw',he₁,he₂⟩ := join_steps (u := u) (v := v) ha hb hu hv hl hr
        (fun p => (hv₀ p).symm)
      refine ⟨w,fun p => (he₁ p (left_mem_Icc.mpr ha)).trans (h₀ p),hc,hw',?_⟩
      intro i hi p
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h|h
      · have e : i = j := Fin.ext h
        subst i
        exact (hf p).congr hw (he₂ p)
      · have hle : launchEnd i ≤ launchTime j :=
          (stepEnd_mono H hw (show i.val+1 ≤ k from h)).trans_eq he
        exact (hd i h p).congr hw ((he₁ p).mono
          (Icc_subset_Icc (launchTime_mem hw i).1 hle))
  obtain ⟨u,h₀,hc,hl,hd⟩ := aux _ le_rfl
  rw [stepEnd_last H hw] at hc hl
  exact ⟨u,h₀,hc,hl,fun j => hd j j.isLt⟩

end Glass
