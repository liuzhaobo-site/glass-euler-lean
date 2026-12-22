import Paper.Sections.LaunchGrid
import Paper.Sections.LeafShape
import Paper.Sections.BirthFactor

/-! §8.3. A short closed interval sees at most one positive-mass
ordinary d label per launch, counting even contacts at the endpoints. -/
noncomputable section
open Real Set MeasureTheory
open scoped Classical
namespace Glass

variable {w l D B V : ℝ} {ι κ : Type*}

theorem launch_hit_unique (hw : 0 < w) (hs : w ≤ 1/4)
    {Y m : ι → ℝ} {S : ι → Set ℝ}
    (hsep : ∀ i j, 0 < m i → 0 < m j → i ≠ j → (w-w^5)/2 ≤ |Y i-Y j|)
    (hS : ∀ i, S i ⊆ Icc (Y i-w^5) (Y i+w^5)) {i j : ι}
    (hi : 0 < m i) (hj : 0 < m j)
    (hx : (S i ∩ Icc l (l+4*w^5)).Nonempty)
    (hy : (S j ∩ Icc l (l+4*w^5)).Nonempty) : i = j := by
  obtain ⟨x,hx,hxl,hxr⟩ := hx
  obtain ⟨y,hy,hyl,hyr⟩ := hy
  obtain ⟨hx₁,hx₂⟩ := hS i hx
  obtain ⟨hy₁,hy₂⟩ := hS j hy
  have hgap : |Y i-Y j| ≤ 6*w^5 := by
    rw [abs_le]
    constructor <;> linarith only [hxl,hxr,hyl,hyr,hx₁,hx₂,hy₁,hy₂]
  have hw' : w^5 ≤ w*(1/4)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hs 4) hw.le
  by_contra hne
  linarith only [hw,hw',hgap,hsep i j hi hj hne]

variable [Fintype ι] [Fintype κ]

theorem local_launch_mass (hw : 0 < w) (hs : w ≤ 1/4)
    (Y m : κ → ι → ℝ) (S : κ → ι → Set ℝ) (birth : κ → ℝ)
    (hsep : ∀ k i j, 0 < m k i → 0 < m k j → i ≠ j →
      (w-w^5)/2 ≤ |Y k i-Y k j|)
    (hS : ∀ k i, S k i ⊆ Icc (Y k i-w^5) (Y k i+w^5))
    (hm : ∀ k i, 0 ≤ m k i) (hb : ∀ k, 0 ≤ birth k) (hD : 0 ≤ D)
    (hcap : ∀ k i, m k i ≤ D*√w*birth k) (ht : ∑ k, birth k ≤ B*V^2)
    (l : ℝ) :
    (∑ k, ∑ i ∈ Finset.univ.filter (fun i => (S k i ∩ Icc l (l+4*w^5)).Nonempty),
      m k i) ≤ D*B*√w*V^2 := by
  let I := fun k => Finset.univ.filter (fun i => (S k i ∩ Icc l (l+4*w^5)).Nonempty)
  have hstep (k) : ∑ i ∈ I k, m k i ≤ D*√w*birth k := by
    by_cases h : ∃ i ∈ I k, 0 < m k i
    · obtain ⟨i,hi,hmi⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi]
      · exact hcap k i
      intro j hj hne
      refine le_antisymm (le_of_not_gt (fun hmj => hne ?_)) (hm k j)
      exact launch_hit_unique hw hs (hsep k) (hS k) hmj hmi
        (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
    · have he : ∀ i ∈ I k, m k i = 0 := fun i hi =>
        le_antisymm (le_of_not_gt (fun hmi => h ⟨i,hi,hmi⟩)) (hm k i)
      rw [Finset.sum_eq_zero he]
      exact mul_nonneg (by positivity) (hb k)
  calc
    _ ≤ ∑ k, D*√w*birth k := Finset.sum_le_sum fun k _ => hstep k
    _ ≤ D*√w*(B*V^2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

theorem local_leaf_mass {φ : ℝ → ℝ} (hφ : IsLeafKernel φ) (hw : 0 < w) (hs : w ≤ 1/4)
    (Y m : κ → ι → ℝ) (birth : κ → ℝ)
    (hsep : ∀ k i j, 0 < m k i → 0 < m k j → i ≠ j →
      (w-w^5)/2 ≤ |Y k i-Y k j|)
    (hm : ∀ k i, 0 ≤ m k i) (hb : ∀ k, 0 ≤ birth k) (hD : 0 ≤ D)
    (hcap : ∀ k i, m k i ≤ D*√w*birth k) (ht : ∑ k, birth k ≤ B*V^2)
    (l : ℝ) :
    (∑ k, ∑ i ∈ Finset.univ.filter (fun i =>
      (tsupport (fun x => leafShape φ (w^5) (x-Y k i)) ∩ Icc l (l+4*w^5)).Nonempty),
      m k i) ≤ D*B*√w*V^2 :=
  local_launch_mass hw hs Y m _ birth hsep (fun k i =>
    (leafShape_translate hφ (pow_pos hw 5) (Y k i)).2.2.1.trans Ioo_subset_Icc_self)
    hm hb hD hcap ht l

/-- A fixed label can receive mass from several cells in its launch
step. Index only its candidate cells. Each contributes its assigned
fraction of the cumulative births, with no summation factor for the
number of cells. Later growth is included through the rate integral. -/
theorem launch_single_mass {P : ℕ} {H₀ : ℝ → ℝ} {s t K birth : ℝ}
    {m r b : ℝ → ℝ} (h : IsCutProfile H₀) (hw : 0 < w) (hr : w ≤ launchResolution P)
    (centres : ι → ℝ) (Y : Fin P → ℝ) (index : ι → Fin (launchSize w))
    (amount : ι → ℝ) (ha : ∀ i, 0 ≤ amount i) (htot : ∑ i, amount i ≤ birth)
    (hst : s ≤ t) (hm : AbsolutelyContinuousOnInterval m s t) (h₀ : m s = 0)
    (hi : IntervalIntegrable r volume s t) (hb : IntervalIntegrable b volume s t)
    (hn : ∀ᵐ u ∂volume.restrict (Icc s t), 0 ≤ b u)
    (he : ∀ᵐ u ∂volume.restrict (Icc s t), deriv m u = r u*m u + b u)
    (hk : (∫ u in s..t, |r u|) ≤ K)
    (hassign : (∫ u in s..t, b u) =
      ∑ i, launchWeight H₀ w (launchGrid w (centres i)) Y (index i) * amount i) :
    m t ≤ (4*exp K)*√w*birth := by
  have hu := (birth_factor_between hst hm h₀.ge hi hb hn he hk).2
  rw [h₀,zero_add,hassign] at hu
  refine hu.trans ?_
  calc
    _ ≤ exp K * ∑ i, 4*√w*amount i := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) (exp_pos _).le
      exact mul_le_mul_of_nonneg_right
        ((launchGrid_weights h hw hr (centres i) Y).2.1 (index i)).2 (ha i)
    _ ≤ exp K * (4*√w*birth) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot (by positivity)) (exp_pos _).le
    _ = _ := by ring

end Glass
