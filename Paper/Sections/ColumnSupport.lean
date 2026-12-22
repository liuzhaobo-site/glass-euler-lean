import Paper.Sections.SpatialColumn
import Paper.Sections.RateSupport

/-! §9.3. A mass derivative can act on other leaves of the same
acoustic group. They stay close enough for the same transport bound. -/
noncomputable section
open MeasureTheory Set Real
open scoped Matrix.Norms.Operator Classical
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ} {L N n : ℕ} {κ ν : Type}
    [Fintype κ] [Fintype ν] {F : MeshRun (Fin L) κ ν N n H}
    {c : ν → ℝ} {J : Finset (Fin L)} {O : Finset κ}

private theorem blend_vanish {ι : Type} [Fintype ι] {ε x : ℝ} {p : ι → ι → ℝ}
    {f : ι → ℝ → ℝ} {m : ι → ℝ} {l : ι}
    (hl : f l x = 0) (h : ∀ i, p i l ≠ 0 → f i x = 0) :
    blendColumn γ ε p f m l x = 0 := by
  rw [blendColumn,hl,zero_smul,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  by_cases he : p i l = 0
  · rw [he,mul_zero,zero_smul]
  rw [h i he,mul_zero,zero_mul,zero_smul]

omit [Fintype ν] in
theorem MeshPlan.spatial_radius
    (hm : MeshPlan F.a F.d F.k F.P c J O φ (meshWidth 0 N))
    (hc : IsCutProfile H₀) (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (S : Finset κ) :
    ∀ t ∈ Icc 0 H, ∀ e x, spatialColumn γ F H₀ S t e x ≠ 0 →
      |x - bandsCenter F.a F.d F.k t e| ≤ 2*meshWidth 0 N := by
  intro t ht e x hn
  by_contra! hfar
  have hshape : bandsShape F.a F.d F.k t e x = 0 := by
    by_contra hz
    exact hfar.not_ge (hm.shape_support t e x hz).le
  apply hn
  have hz : baseDensity γ F H₀ S t e x = 0 := by
    rcases e with (l|i)|r
    · change F.a.φ l (x-F.a.X l t) = 0 at hshape
      change 2*meshWidth 0 N < |x-F.a.X l t| at hfar
      simp only [baseDensity,Sum.elim_inl]
      apply blend_vanish
      · exact hshape
      intro i hi
      have h₀ : 0 ≤ groupWeight H₀ (meshWidth 0 N) (fun j => F.a.X j 0) t i l := by
        unfold groupWeight cutArray
        split
        · exact zero_le_one
        exact (cutWeight_range hc _ _ _).1
      have hp := h₀.lt_of_ne (Ne.symm hi)
      have hd := F.a.group_distance hc hm.small.1 ht hs.1 hs.2.1 hp (hs.2.2 i l)
      rw [(hm.left i).2]
      apply leafShape_zero hm.kernel (pow_pos hm.small.1 5)
      have hw : meshWidth 0 N ^ 5 ≤ meshWidth 0 N :=
        pow_le_of_le_one hm.small.1.le (by linarith [hm.small.2]) (by decide)
      have htri := abs_sub_le x (F.a.X i t) (F.a.X l t)
      rw [abs_sub_comm (F.a.X i t)] at htri
      linarith only [hfar,hd,hw,htri,hm.small.1]
    · change F.d.φ i (x-F.d.X i t) = 0 at hshape
      simp only [baseDensity,Sum.elim_inl,Sum.elim_inr]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        apply blend_vanish
        · exact hshape
        intro j hj
        by_cases he : j = i
        · subst j
          exact hshape
        exact (hj (ite_eq_right he)).elim
      rw [ite_eq_right hi,hshape,zero_smul]
    · change F.k.φ r (x-F.k.X r t) = 0 at hshape
      simp only [baseDensity,Sum.elim_inr,hshape,zero_smul]
  simp only [spatialColumn,hz,mul_zero,zero_mul]

private theorem radius_scale (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)) :
    2*meshWidth 0 N ≤ √(meshWidth 0 N) :=
  Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hw.2 hw.1.le])

omit [Fintype ν] in
theorem MeshPlan.column_support
    (hm : MeshPlan F.a F.d F.k F.P c J O φ (meshWidth 0 N))
    (hc : IsCutProfile H₀) (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (S : Finset κ) :
    ∀ t ∈ Icc 0 H, ∀ e x, spatialColumn γ F H₀ S t e x ≠ 0 →
      |x - bandsCenter F.a F.d F.k t e| ≤ 4*√(meshWidth 0 N) := by
  intro t ht e x hx
  exact (hm.spatial_radius (F := F) hc hs S t ht e x hx).trans
    ((radius_scale hm.small).trans (by linarith [Real.sqrt_nonneg (meshWidth 0 N)]))

theorem BookTrial.rate_column_support {h B : ℝ}
    (hb : BookTrial F.a F.d F.k F.P h B)
    (hm : MeshPlan F.a F.d F.k F.P c J O φ (meshWidth 0 N))
    (hc : IsCutProfile H₀) (hs : SharedSpeed F.a H₀ (meshWidth 0 N)) (S : Finset κ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H), ∀ᵐ x, ∀ e, (F.P t x).rate e ≠ 0 →
      ∀ y, spatialColumn γ F H₀ S t e y ≠ 0 → |x-y| ≤ 4*√(meshWidth 0 N) := by
  filter_upwards [hm.good hb,ae_restrict_mem measurableSet_Icc] with t hr ht
  filter_upwards [hr] with x hx
  intro e he y hy
  have hu := hm.spatial_radius (F := F) hc hs S t ht e y hy
  refine (abs_sub_le x (bandsCenter F.a F.d F.k t e) y).trans ?_
  rw [abs_sub_comm (bandsCenter F.a F.d F.k t e)]
  linarith only [hu,hm.rate_center hx ht e he,radius_scale hm.small]

end Glass
