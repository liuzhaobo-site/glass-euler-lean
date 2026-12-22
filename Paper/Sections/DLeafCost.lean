import Paper.Sections.DLeafSingleton

/-! §9.3. The principal d contribution on the physical strip.
All separation, smallness and field bounds are uniform in the mesh. -/
noncomputable section
open MeasureTheory Set Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ}

private theorem d_leaf_space {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
    {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ} {t : ℝ}
    (h₀ : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → meshWidth 0 N < |F.d.X a 0 - F.d.X b 0|)
    (hs : ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t) :
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N/2 ≤ |F.d.X i t - F.d.X j t| := by
  have h (i j : S) (hne : i.val ≠ j.val) (hle : F.d.X j 0 ≤ F.d.X i 0) :
      meshWidth 0 N/2 ≤ |F.d.X i t - F.d.X j t| := by
    have he := h₀ i i.property j j.property hne
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at he
    exact le_trans (by linarith only [he,hs j i hle] :
      meshWidth 0 N/2 ≤ F.d.X i t - F.d.X j t) (le_abs_self _)
  intro i hi j hj he
  rcases le_total (F.d.X j 0) (F.d.X i 0) with hle|hle
  · exact h ⟨i,hi⟩ ⟨j,hj⟩ he hle
  rw [abs_sub_comm]
  exact h ⟨j,hj⟩ ⟨i,hi⟩ he.symm hle

theorem d_leaf_cost (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ} {c b : ℝ}
      {F : MeshRun (Fin L) κ ν N n H} {H₀ φ : ℝ → ℝ} {O S : Finset κ}
      {J : Finset (Fin L)} {y : ν → ℝ} {W : Weights N c b}
      {r : Fin (10*N) ≃ ν} {tag : CellTag (Fin L) N n} {u : Fin (n+1) → Fin (10*N) → κ},
      F.Valid γ (reference γ) c b → bandsMass F.a F.d F.k 0 ≤ η →
      MeshSchedule J tag W F r u y O S φ → MeshGaps F H₀ S → MeshGenerators γ F H₀ S →
      PrincipalMotion γ F S → (∀ᵐ t ∂dx H, CenterFlow F t) →
      let w := meshWidth 0 N
      ∀ᵐ t ∂dx H, ∀ i ∈ S, ∀ ψ : Test, UnitTest 1 H ψ →
        ‖∫ x in Ioo (0:ℝ) 1, (F.d.labelDensity t x i * ψ (t,x)) •
          frozenTerm γ (trialZ γ F.U t x) (F.R t (ld i)) (F.v t (ld i))‖ ≤
        C * (w*F.d.m i t + F.d.m i t *
          (∫ x in Icc (F.d.X i t - w^5) (F.d.X i t + w^5),
            bandDensity F.a.X F.a.m F.a.φ t x + bandDensity F.k.X F.k.m F.k.φ t x)) := by
  let P := stateMatrix γ (reference γ)
  obtain ⟨K,hK,hfields⟩ := label_bounds hg
  let B := max K 2
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  obtain ⟨δ,C,hδ,hC,hf⟩ := d_leaf_singleton hg (P := P)
    (show 0 < P 0 0 from exp_pos _).ne' (show 0 < P 2 2 from exp_pos _).ne' hB
  obtain ⟨α,hα,hsmall⟩ := trial_matrix_small hg hH (reference γ) hδ
  obtain ⟨β,_,hβ,_,htrib⟩ := trial_conclusion hg (show reference γ 1 = 0 from rfl) hH
  let η := min α (min β (min (δ/2) (1/24)))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,C,hη,hC,?_⟩
  intro κ ν _ _ L N n c b F H₀ φ O S J y W r tag u hv hmass hm he hgen hp hflow w
  obtain ⟨hα',hβ',hδ',hη'⟩ : η ≤ α ∧ η ≤ β ∧ η ≤ δ/2 ∧ η ≤ 1/24 := by
    simpa only [η,le_min_iff] using (le_refl η)
  have hd := (MeasurableRows.data _ _ _ hv.rows hv.ba hv.bd hv.bk).1
  have htot := htrib _ ⟨hη.le,hβ'⟩ hv.motion hd hv.eq hmass
  have hbands := htot.2.1.bands
  have hsys := hv.motion.preliminary (right_mem_Icc.mpr hH) hη htot.2.2.1
  have hnear := hsmall η ⟨hη.le,hα'⟩ hsys
  have hfield := hsys.fields (by linarith only [hη']) (fun M h => (hfields M h).1)
  have hstart := hm.table.starts hm.cover hm.unique
  have hsep := (hp.edges hv.motion hm.mesh hbands).separated hg hH hη' hbands.ta hbands.tk
    hm.mesh.small hstart
  have hvel : ∀ᵐ t ∂dx H, ∀ i : S, let z := F.U t (F.d.X i t - w^5)
      F.v t (ld i) = -acousticC γ (log (pressure γ z)) (entropy γ z) * chi γ (-F.d.m i t) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [hflow,ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hp i)]
      with t hc ht
    exact (hc.2 i).unique ht
  filter_upwards [hvel,ae_restrict_mem measurableSet_Ioo] with t hvel' ht'
  have ht : t ∈ Icc 0 H := Ioo_subset_Icc_self ht'
  have hfB (e) : ‖F.R t e‖ ≤ B := (hfield t ht e).trans (le_max_left _ _)
  have hspace := d_leaf_space (F := F) hstart (hsep t ht)
  have hw : 0 < w := hm.mesh.small.1
  have hw₅ : 0 < w^5 := pow_pos hw _
  have hpow : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hm.mesh.small.2 4) hw.le
  have hcont : Continuous (runR F t) := continuous_finsetSum _ fun e _ =>
    (bandsQ_spec F.a F.d F.k ht e).1.smul continuous_const
  let τ := fun x => bandDensity F.a.X F.a.m F.a.φ t x + bandDensity F.k.X F.k.m F.k.φ t x
  have hτ : Continuous τ :=
    (continuous_finsetSum _ (fun i _ => (F.a.label_spec ht i).1)).add
      (continuous_finsetSum _ (fun i _ => (F.k.label_spec ht i).1))
  intro i hi ψ hψ
  let a := F.d.X i t - w^5
  let z := F.U t a
  let d := F.d.X i t + w^5
  have hmδ : F.d.m i t ≤ δ := by
    have hu : F.d.m i t ≤ F.d.total t := by
      rw [← F.d.label_mass i]
      exact (Finset.single_le_sum (f := fun j => ∫ x, F.d.labelDensity t x j)
        (fun j _ => integral_nonneg (F.d.density_pos ht · j)) (Finset.mem_univ i)).trans
          (F.d.label_total ht)
    exact hu.trans ((F.d.before_total ht).trans (hbands.td.trans (by linarith only [hδ'])))
  have hq : (∫ x in a..d, F.d.labelDensity t x i) = F.d.m i t := by
    simp only [TrialBand.labelDensity,(hm.mesh.right i).2]
    exact leaf_enclosed hm.mesh.kernel hw₅ (y := F.d.X i t) le_rfl le_rfl _
  have hqz (x : ℝ) (hx : x ∉ Ioo a d) : F.d.labelDensity t x i = 0 := by
    have hn : w^5 ≤ |x - F.d.X i t| := by
      by_contra! h
      exact hx (by unfold a d; constructor <;> linarith only [abs_lt.mp h])
    rw [TrialBand.labelDensity,(hm.mesh.right i).2,leafShape_zero hm.mesh.kernel hw₅ hn,mul_zero]
  refine hf H t (log (pressure γ z)) (z 1) (entropy γ z) a d (F.d.m i t) w
    (by unfold a d; linarith only [hw₅]) (by unfold a d; linarith only [hpow,hw]) hmδ
    (fun x => F.d.labelDensity t x i) τ ψ (trialZ γ F.U t) (runR F t) _ _
    (F.d.label_spec ht i).1 hq hqz hψ hcont.continuousOn hτ.continuousOn
    (fun x _ => hv.motion.spatial t ht x) rfl ?_ (hvel' ⟨i,hi⟩) (hfB _)
    ((hv.motion.speed t ht _).trans (le_max_right _ _)) ?_
  · rw [hgen.right t ht i,ite_eq_left hi]
  intro x hx
  refine ⟨F.d.density_pos ht x i,hnear t ht x,
    add_nonneg (F.a.density_nonneg t ht x) (F.k.density_nonneg t ht x),?_⟩
  exact d_leaf_field ht hfB (fun j h => he.d_exclusion hm.mesh.small ht hm.mesh.kernel
    (fun j => (hm.mesh.right j).2) hspace hi hx h)

end Glass
