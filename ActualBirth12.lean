import OrdinaryBirth12

/-! The birth sheet is read from the same ordered coefficient table as in the
fixed mass equation. Neither measurability nor an external birth budget is assumed. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}


variable {D : Fin L → κ → ℝ}

private theorem density_box_paper {ι : Type} {j : SpeedBand} (a : TrialBand ι j H)
    (i : ι) :
    ContinuousOn (fun p : Unit × ℝ × ℝ => a.labelDensity p.2.1 p.2.2 i)
      (univ ×ˢ (Icc (0:ℝ) H ×ˢ Icc (-1/8:ℝ) (9/8))) := by
  have ht : MapsTo (fun p : Unit × ℝ × ℝ => p.2.1)
      (univ ×ˢ (Icc (0:ℝ) H ×ˢ Icc (-1/8:ℝ) (9/8))) (Icc 0 H) := fun _ h => h.2.1
  exact ((a.cont i).comp continuous_snd.fst.continuousOn ht).mul
    ((a.shape i).comp_continuousOn (continuous_snd.snd.continuousOn.sub
      ((a.lip i).continuousOn.comp continuous_snd.fst.continuousOn ht)))


theorem Fixed.birth_sheet (u : Fixed γ V F H₀ φ r S y J M D)
    (hg : 1 < γ) (hh : 0 < H) (hc : IsCutProfile H₀)
    (c : Calibrated γ (stateMatrix γ (reference γ) 0 0) δ a b)
    (ho : F.Observables γ) {W : ℝ} (hW : 0 < W)
    (hu : UniformColumns γ H W (reference γ)) (hd : 2*W ≤ δ)
    (hb : bandsMass F.a F.d F.k H ≤ 2*W)
    (ha : ∀ s ∈ Ico 0 H, ∀ l, F.v s (la l) ∈ Icc (1/2:ℝ) (3/2))
    (hi : ∀ s ∈ Ico 0 H, ∀ i, F.v s (ld i) ∈ Icc (-3/2:ℝ) (-1/2)) :
    BirthSheet γ b F H₀ S M.d.time (fun z => (meshData γ F H₀ r M u.mesh D z).book) := by
  have g : TrialData γ H W (stateMatrix γ (reference γ) 0 0) δ
      (fun _ : Unit => F) H₀ S := by
    have he := right_mem_Icc.mpr hh.le
    have hs := hu he (u.motion.preliminary he hW hb)
    refine ⟨fun _ => ho,?_,continuous_const,?_,fun _ => Eventually.of_forall fun _ => continuousAt_const,
      fun _ _ => Eventually.of_forall fun _ => continuousAt_const,
      fun _ _ => Eventually.of_forall fun _ => continuousAt_const,
      fun _ _ => Eventually.of_forall fun _ => continuousAt_const,
      fun _ _ _ => Eventually.of_forall fun _ => continuousAt_const⟩
    · intro _ s h
      have ht := Ico_subset_Icc_self h
      have hm := (bandsMass_mono F.a F.d F.k ht he ht.2).trans hb
      obtain ⟨hla,hld⟩ := u.motion.fields ht hm
      exact ⟨(hs s ht).1,(hs s ht).2,hm,
        fun l => ⟨by rw [abs_of_nonneg (hla l).1]; exact (hla l).2.trans hd,
          (u.motion.left s ht l).2⟩,
        fun i => ⟨by rw [abs_of_nonneg (hld i).1]; exact (hld i).2.trans hd,
          (u.motion.right s ht i).2⟩,
        u.motion.fixed s ht,ha s h,hi s h⟩
    · rintro ((l|i)|k)
      · exact density_box_paper F.a l
      · exact density_box_paper F.d i
      · exact density_box_paper F.k k
  have hf : meshWidth 0 N ≤ launchResolution (Fintype.card S) := u.fine.trans (min_le_left _ _)
  have hw := mesh_width_pos 0 u.mesh
  constructor
  · obtain ⟨j₀,_⟩ := launchTime_step hw (show (0:ℝ) ∈ Ico 0 H from ⟨le_rfl,hh⟩)
    let i := (M.d.grid (j₀,⟨0,by have := u.mesh; omega⟩)).val
    obtain ⟨_,family⟩ := g.family hg hc c u.flag hf r M u.mesh
    obtain ⟨_,hp⟩ := (family.outgoing (.inr i)).packet
    have hi := hp.dom.mono' (hp.meas ()).aestronglyMeasurable (by simpa using hp.bound ())
    exact hi
  have hm : ∀ᵐ s ∂volume.restrict (Icc 0 H), s ∈ Ioo 0 H := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hm] with s ht
  obtain ⟨j,hj,_⟩ := launchTime_unique hw (Ioo_subset_Ico_self ht)
  refine Eventually.of_forall fun x => ?_
  obtain ⟨hr,hroute,hmask,_⟩ := solved (r:=r) (hN:=u.mesh) (M:=M) (z:=(s,x))
    hg hc c u.flag (Ioo_subset_Ico_self ht) (g.slices () s (Ioo_subset_Ico_self ht)) hf
  rw [M.routing_step u.mesh H₀ F.d.X (z:=(s,x)) (Ioo_subset_Ico_self ht) hj] at hroute
  exact ⟨_,_,_,u.representative (s,x),⟨M.pairedAt hc hf hj hroute,hr.flag,hr.ad,hr.ak,hr.kd⟩,
    (M.fromSites hf hj (u.path.anchored hw) hmask.active hroute).candidates⟩

end RateMap
end Glass.Reverse12.Weighted

