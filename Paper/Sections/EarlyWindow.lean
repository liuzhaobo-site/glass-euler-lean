import Paper.Sections.MeshPlan

/-! §8.5. A principal label is absent from the mesh at early times.
Outside the mesh the allocations vanish, even where that label is present. -/
open Set MeasureTheory Filter
namespace Glass
variable {H w u z : ℝ} {φ : ℝ → ℝ}

theorem CenterHit.label_window {α : Type} {j : SpeedBand} {F : TrialBand α j H} {i : α}
    (hh : CenterHit H (F.X i)) (hφ : IsLeafKernel φ) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (hv : AcousticBand H (-1) (F.X i) ∨ AcousticBand H 1 (F.X i))
    (he : F.φ i = leafShape φ (w^5))
    (hu : u ∈ Icc 0 H) (hz : z ∈ Icc (-1:ℝ) 2) (hp : 0 < F.labelDensity u z i) :
    |u-H/2| ≤ 210 ∧ |z+u/2-H/4| ≤ 107 := by
  obtain ⟨t,ht,hy,hτ⟩ := hh
  have hw' : w ≤ 1 := by linarith [hw.2]
  have hn : F.φ i (z-F.X i u) ≠ 0 := right_ne_zero_of_mul hp.ne'
  rw [he] at hn
  exact principal_leaf_window hφ (pow_pos hw.1 5)
    (pow_le_of_le_one hw.1.le hw' (by decide)) hw' (F.lip i) hv ht hy rfl hτ hu hz hn

variable {ι κ ν : Type}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν} {c : ν → ℝ} {J : Finset ι} {O : Finset κ}

theorem MeshPlan.principal_window (hm : MeshPlan a d k P c J O φ w)
    (i : κ) (hi : i ∉ O) {u z : ℝ} (hu : u ∈ Icc 0 H) (hz : z ∈ Icc (-1:ℝ) 2)
    (hp : 0 < d.labelDensity u z i) : |u-H/2| ≤ 210 ∧ |z+u/2-H/4| ≤ 107 :=
  (hm.principal i hi).label_window (F := d) (i := i) hm.kernel hm.small
    (Or.inr (hm.right i).1) (hm.right i).2 hu hz hp

theorem MeshPlan.target_window (hm : MeshPlan a d k P c J O φ w)
    (l : ι) (hl : l ∉ J) {u z : ℝ} (hu : u ∈ Icc 0 H) (hz : z ∈ Icc (-1:ℝ) 2)
    (hp : 0 < a.labelDensity u z l) : |u-H/2| ≤ 210 ∧ |z+u/2-H/4| ≤ 107 :=
  (hm.target l hl).label_window (F := a) (i := l) hm.kernel hm.small
    (Or.inl (hm.left l).1) (hm.left l).2 hu hz hp

theorem MeshPlan.early_inside (hm : MeshPlan a d k P c J O φ w) (hH : 512 ≤ H)
    {s x : ℝ} (hs : s ∈ Icc 0 32) (hx : x ∈ Icc (-1:ℝ) 2) :
    (∀ i ∉ O, d.labelDensity s x i = 0) ∧ (∀ l ∉ J, a.labelDensity s x l = 0) := by
  have ht : s ∈ Icc 0 H := ⟨hs.1,by linarith [hs.2]⟩
  have hfar : ¬ |s-H/2| ≤ 210 := by
    intro h
    linarith [(abs_le.mp h).1,hs.2]
  constructor
  · intro i hi
    exact le_antisymm (le_of_not_gt fun hp =>
      hfar (hm.principal_window i hi ht hx hp).1) (d.density_pos ht x i)
  · intro l hl
    exact le_antisymm (le_of_not_gt fun hp =>
      hfar (hm.target_window l hl ht hx hp).1) (a.density_pos ht x l)

variable [Fintype ι] [Fintype κ] [Fintype ν]

theorem MeshPlan.early (hm : MeshPlan a d k P c J O φ w) (hH : 512 ≤ H) :
    ∀ᵐ s ∂volume.restrict (Icc 0 32), ∀ᵐ x, (∀ i ∉ O, d.labelDensity s x i = 0) ∨
      (∀ n, (P s x).rate n = 0) := by
  have hsub : Icc (0:ℝ) 32 ⊆ Icc 0 H := Icc_subset_Icc_right (by linarith)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hm.routing,
    ae_restrict_mem measurableSet_Icc] with s hr hs
  filter_upwards [hr] with x hx
  by_cases hz : Silent (P s x)
  · exact Or.inr hz.rates.2.2.2
  exact Or.inl (hm.early_inside hH hs (hx.inside hz)).1

end Glass
