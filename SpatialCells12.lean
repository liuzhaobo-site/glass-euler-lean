import SpatialTraces12

/-! A finite family of centered windows isolates every large oscillation.
The family is chosen once, before sending the width to zero. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.JumpSign12

variable {L ρ : ℝ} {p : State} {g : Profile} {K : Set ℝ}

def windows (s : Finset ℝ) (h : ℝ) : Set ℝ := ⋃ x ∈ s, Icc (x-h) x

theorem finite_windows (hc : IsCompact K) (hs : K ⊆ Ioo 0 L)
    (ht : ∀ x ∈ Ioo 0 L, ∃ u ∈ closedBall p ρ, ∃ v ∈ closedBall p ρ, RegulatedAt g x u v)
    {η : ℝ} (he : 0 < η) :
    ∃ s : Finset ℝ, (∀ x ∈ s, x ∈ Ioo 0 L) ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ y ∈ K, y ∉ windows s h → ∀ z ∈ Icc 0 h, ‖g (y+z)-g y‖ ≤ 2*η := by
  classical
  have aux (x : K) : ∃ r : ℝ, 0 < r ∧ ∃ u v : State, ∀ z ∈ ball x.val (2*r),
      (z < x.val → ‖g z-u‖ ≤ η) ∧ (x.val < z → ‖g z-v‖ ≤ η) := by
    obtain ⟨u,_,v,_,hw⟩ := ht _ (hs x.property)
    obtain ⟨a,b,hab,hg⟩ := hw.sides he
    obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hab.1 hab.2)
    refine ⟨d/2,by positivity,u,v,fun z hz => hg z (hsub ?_)⟩
    rwa [show 2*(d/2) = d by ring] at hz
  choose r hr hu using aux
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun x : K => ball x.val (r x))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hr _)⟩)
  refine ⟨t.image Subtype.val,fun x hx => ?_,?_⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hs i.property
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i ∈ t, h < r i :=
    (eventually_all_finset t).mpr (fun i _ => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hr i)))
  filter_upwards [hsmall] with h hh
  intro y hy hn z hz
  obtain ⟨i,hi,hyw⟩ := mem_iUnion₂.mp (ht hy)
  obtain ⟨u,v,hg⟩ := hu i
  have hdi : dist y i.val < r i := mem_ball.mp hyw
  have hy' : y ∈ ball i.val (2*r i) := mem_ball.mpr (by linarith [hr i])
  have hz' : y+z ∈ ball i.val (2*r i) := by
    rw [mem_ball]
    apply (dist_triangle (y+z) y i.val).trans_lt
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hz.1]
    linarith [hh i hi,hz.2]
  have hexc : y ∉ Icc (i.val-h) i.val := fun ha =>
    hn (mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,ha⟩)
  have hbound (w : State) (hw : ‖g (y+z)-w‖ ≤ η) (hw' : ‖g y-w‖ ≤ η) :
      ‖g (y+z)-g y‖ ≤ 2*η := by
    rw [← dist_eq_norm,two_mul]
    apply (dist_triangle _ w _).trans
    rw [dist_comm w (g y),dist_eq_norm,dist_eq_norm]
    exact add_le_add hw hw'
  rcases lt_or_ge i.val y with hright | hleft
  · exact hbound v ((hg _ hz').2 (by linarith [hz.1])) ((hg _ hy').2 hright)
  · have hyx : y < i.val-h := lt_of_not_ge (fun H => hexc ⟨H,hleft⟩)
    exact hbound u ((hg _ hz').1 (by linarith [hz.2]))
      ((hg _ hy').1 (by linarith [hz.1,hz.2]))

end Glass.JumpSign12
