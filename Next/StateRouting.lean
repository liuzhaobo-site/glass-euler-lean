import Next.TrialState
import Paper.Sections.LaunchStepsODE

/-! §§8.1, 8.5. A common active batch at almost every time determines
all the rows. The weights read only the principal coordinates at its
left endpoint. Recover the original addresses of the sorted payers. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace Glass
variable {H : ℝ} {N : ℕ}

theorem launch_steps_ae (hw : 0 < meshWidth 0 N)
    {P : LaunchBatch H N → ℝ → Prop}
    (hp : ∀ j, ∀ᵐ t ∂volume.restrict (Ico (launchTime j) (launchEnd j)), P j t) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∃ j : LaunchBatch H N,
      t ∈ Ico (launchTime j) (launchEnd j) ∧
      t ∈ Ico (launchTime j) (launchTime j + meshWidth 0 N) ∧ P j t := by
  have ha := ae_all_iff.mpr fun j => (ae_restrict_iff' measurableSet_Ico).mp (hp j)
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ha] with t ht h
  obtain ⟨j,hj⟩ := launchTime_step hw (show t ∈ Ico 0 H from ⟨ht.1.le,ht.2⟩)
  have he : t < launchEnd j := by
    rw [(launchEnd_spec hw j).1]
    exact lt_min ht.2 hj.2
  exact ⟨j,⟨hj.1,he⟩,hj,h j ⟨hj.1,he⟩⟩

namespace LeafTable
variable {n : ℕ} {κ : Type} {H₀ : ℝ → ℝ}
  {e : DyadicLabel N n ↪ κ} {T : LaunchTable H N (DyadicLabel.principals e)}
  {F : Run H N n κ} {σ : Order H N n} {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}
  {u : ℝ → State (Fin (count H N n)) κ (Fin (10*N))}

theorem LaunchRule.of_steps
    (r : Fin (Fintype.card (DyadicLabel.principals e)) ≃ ↥(DyadicLabel.principals e))
    (hX : ∀ i, ∀ t ∈ Icc 0 H, F.d.X i t = dCenterCLM i (u t))
    (hstart : ∀ i ∉ DyadicLabel.principals e, dCenterCLM i (u (T.time i)) = T.center i)
    (hrows : ∀ j : LaunchBatch H N,
      ∀ᵐ t ∂volume.restrict (Ico (launchTime j) (launchEnd j)), ∀ᵐ x,
        (¬ Silent (F.P t x) → x ∈ meshCell 0 N (F.P t x).dest.val) ∧
        (∀ a, (F.P t x).payer a = σ.symm (comp H N n (a,j))) ∧
        (F.P t x).w = T.weights H₀ hw j (F.P t x).dest (Y r (u (launchTime j)))) :
    LaunchRule H₀ (originalPayers σ F) T hw := by
  refine ⟨r,fun i hi => (hX i _ (Ico_subset_Icc_self (T.time_mem hw.1 hi))).trans (hstart i hi),?_⟩
  filter_upwards [launch_steps_ae hw.1 hrows] with t ht
  obtain ⟨j,_,hj,hj'⟩ := ht
  have hy : Y r (u (launchTime j)) = (fun k => F.d.X (r k) (launchTime j)) :=
    funext fun k => (hX (r k) _ (Ico_subset_Icc_self (launchTime_mem hw.1 j))).symm
  filter_upwards [hj'] with x hx
  refine ⟨j,hj,hx.1,?_,?_⟩
  · intro a
    change σ ((F.P t x).payer a) = comp H N n (a,j)
    rw [hx.2.1 a,Equiv.apply_symm_apply]
  · exact hx.2.2.trans (congrArg (T.weights H₀ hw j (F.P t x).dest) hy)

end LeafTable
end Glass
