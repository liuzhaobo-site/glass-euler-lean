import Next.SpaceDiff

open Set
namespace Glass.Tilt

/-- The two equations with inputs ordered by the family being solved. -/
def diagonalAt (F : Velocities) (z : Bool → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  ∀ i, ContDiffAt ℝ 1 (z i) p ∧
    fderiv ℝ (z i) p (1,(F i (pointArgs z i p)).1) = (F i (pointArgs z i p)).2

variable {h M : ℝ} {X P : Labels} {F : Velocities} {w : Bool → ℝ → ℝ}

theorem smoothFlow.diagonal (hs : smoothFlow h F X P) (hx : admissible M X)
    (hp : slopeBox M P) (q : ℝ × ℝ) (ht : q.1 ∈ Ioo (-h) h) :
    diagonalAt F (profile X) q := by
  intro i
  refine ⟨hs.profile_diff hx hp i ht,?_⟩
  let p := labelMap X i q
  have ht' : p.1 ∈ Ioo (-h) h := ht
  have hg := hs.profile_diff hx hp i (q := spaceMap X i p) ht'
  obtain ⟨hc,hD⟩ := hs.space_diff i ht'
  obtain ⟨hf,hV⟩ := hs i p ht'
  have he : profile X i ∘ spaceMap X i = fun u => (pairFlow X i u).2 :=
    funext (hx.profile_spaceMap i)
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt.snd.fderiv
  rw [← he, fderiv_comp p (hg.differentiableAt one_ne_zero)
    (hc.differentiableAt one_ne_zero)] at hd
  have hv := DFunLike.congr_fun hd ((1,0) : ℝ × ℝ)
  change fderiv ℝ (profile X i) (spaceMap X i p) (fderiv ℝ (spaceMap X i) p (1,0)) =
    (fderiv ℝ (pairFlow X i) p (1,0)).2 at hv
  rw [hD,hV] at hv
  simp only [one_mul,zero_mul,add_zero,one_smul,zero_smul] at hv
  have hpq : spaceMap X i p = q := hx.spaceMap_labelMap i q
  rw [← hpq,hx.pointArgs_spaceMap]
  exact hv

theorem trajectoryEq.initial (ht : trajectoryEq h w F X) (hh : 0 ≤ h)
    (hx : admissible M X) (i : Bool) (x : ℝ) :
    profile X i (0,x) = w i x := by
  have he : X i (0,x) = (0,w i x) := by
    rw [ht i 0 ⟨neg_nonpos.mpr hh,hh⟩,intervalIntegral.integral_same,add_zero]
  have hm : spaceMap X i (0,x) = (0,x) := by simp [spaceMap,flowX,he]
  have hb := hx.profile_spaceMap i (0,x)
  rwa [hm,he] at hb

end Glass.Tilt

