import Paper.Sections.LeafShape
import Paper.Sections.Mesh

/-! §§8.5–9.2. The stationary labels on the full mesh of Lemma 6.1.
All bounds hold on closed cells, including both sides of a shared endpoint. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Glass

variable {k : ℕ} {φ : ℝ → ℝ} {m : Fin (10*k) → ℝ} {x z : ℝ}

def meshCenter (k : ℕ) (i : Fin (10*k)) := meshEdge 0 k i.val + meshWidth 0 k / 2

theorem meshCenter_half (k : ℕ) (i : Fin (10*k)) :
    x ∈ meshCell 0 k i.val ↔ |x-meshCenter k i| ≤ meshWidth 0 k / 2 := by
  have he : meshEdge 0 k (i.val+1) = meshEdge 0 k i.val + meshWidth 0 k := by
    unfold meshEdge
    push_cast
    ring
  rw [meshCell, mem_Icc, he, abs_le, meshCenter]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem meshCenter_mem (hk : 0 < k) (i : Fin (10*k)) :
    meshCenter k i ∈ Icc (-1/8:ℝ) (9/8) := by
  have hw := mesh_width_pos 0 hk
  have hmono : Monotone (meshEdge 0 k) := by
    intro a b hab
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hw.le) _
  have hi : meshCenter k i ∈ meshCell 0 k i.val :=
    (meshCenter_half k i).mpr (by rw [sub_self,abs_zero]; positivity)
  obtain ⟨_,hl,hu,_⟩ := mesh_geometry 0 hk
  rw [mem_Icc, ← hl, ← hu]
  exact ⟨(hmono (Nat.zero_le _)).trans hi.1, hi.2.trans (hmono i.isLt)⟩

theorem meshCenter_dist (hk : 0 < k) (i : Fin (10*k)) (hx : x ∈ meshCell 0 k i.val) :
    |x-meshCenter k i| ≤ meshWidth 0 k :=
  ((meshCenter_half k i).mp hx).trans (half_le_self (mesh_width_pos 0 hk).le)

def meshStationary (k : ℕ) (φ : ℝ → ℝ) (m : Fin (10*k) → ℝ) (x : ℝ) :=
  ∑ i, m i * leafShape φ (2*meshWidth 0 k) (x-meshCenter k i)

theorem meshStationary_single (hφ : IsLeafKernel φ) (hk : 0 < k) (hm : ∀ i, 0 ≤ m i)
    (i : Fin (10*k)) (x : ℝ) :
    m i * leafShape φ (2*meshWidth 0 k) (x-meshCenter k i) ≤ meshStationary k φ m x := by
  have hw := mesh_width_pos 0 hk
  exact Finset.single_le_sum (fun j _ =>
    mul_nonneg (hm j) (leafShape_nonneg hφ (show 0 < 2*meshWidth 0 k by positivity)
      (x-meshCenter k j))) (Finset.mem_univ i)

theorem meshStationary_lower (hφ : IsLeafKernel φ) (hk : 0 < k) (hm : ∀ i, 0 ≤ m i)
    (i : Fin (10*k)) (hx : x ∈ meshCell 0 k i.val) :
    m i / (4*meshWidth 0 k) ≤ meshStationary k φ m x := by
  rw [← mul_one_div]
  exact (mul_le_mul_of_nonneg_left
    (leafShape_stationary hφ (mesh_width_pos 0 hk) (meshCenter_dist hk i hx))
    (hm i)).trans (meshStationary_single hφ hk hm i x)

/-- §8.5. A stationary contribution produced at z in cell i and sampled
at x lies within three mesh widths of its production point. -/
theorem meshStationary_production (hφ : IsLeafKernel φ) (hk : 0 < k)
    (i : Fin (10*k)) (hz : z ∈ meshCell 0 k i.val)
    (hx : leafShape φ (2*meshWidth 0 k) (x-meshCenter k i) ≠ 0) :
    |x-z| ≤ 3*meshWidth 0 k := by
  have hw := mesh_width_pos 0 hk
  have hl : |x-meshCenter k i| < 2*meshWidth 0 k :=
    lt_of_not_ge fun he => hx (leafShape_zero hφ (by positivity) he)
  have hr := meshCenter_dist hk i hz
  rw [abs_sub_comm z] at hr
  exact (abs_sub_le _ (meshCenter k i) _).trans (by linarith)

theorem meshStationary_support (hφ : IsLeafKernel φ) (hk : 2 ≤ k) (m : Fin (10*k) → ℝ) :
    tsupport (meshStationary k φ m) ⊆ Ioo (-1/4) (5/4) := by
  have hk' : 0 < k := by omega
  have hw := mesh_width_pos 0 hk'
  have hs : meshWidth 0 k ≤ 1/16 := by
    have hk'' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
    unfold meshWidth
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith
  let f (i : Fin (10*k)) := fun y => leafShape φ (2*meshWidth 0 k) (y-meshCenter k i)
  have ht : tsupport (meshStationary k φ m) ⊆ ⋃ i, tsupport (f i) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun i => isClosed_tsupport (f i))
    intro y hy
    change (∑ i, m i * f i y) ≠ 0 at hy
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact mem_iUnion.mpr ⟨i,subset_closure (show f i y ≠ 0 from right_ne_zero_of_mul hi)⟩
  exact ht.trans (iUnion_subset fun i =>
    leafShape_stationary_support hφ hw hs (meshCenter_mem hk' i))

theorem meshStationary_spec (hφ : IsLeafKernel φ) (hk : 2 ≤ k) (hm : ∀ i, 0 ≤ m i) :
    ContDiff ℝ ∞ (meshStationary k φ m) ∧
    (∀ x, 0 ≤ meshStationary k φ m x) ∧
    tsupport (meshStationary k φ m) ⊆ Ioo (-1/4) (5/4) ∧
    Integrable (meshStationary k φ m) ∧
    (∫ x, meshStationary k φ m x) = ∑ i, m i := by
  have hw := mesh_width_pos 0 (show 0 < k by omega)
  have h (i : Fin (10*k)) := leafShape_translate hφ
    (show 0 < 2*meshWidth 0 k by positivity) (meshCenter k i)
  refine ⟨?_,?_,meshStationary_support hφ hk m,?_,?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (h i).1
  · exact fun x => Finset.sum_nonneg fun i _ => mul_nonneg (hm i) ((h i).2.1 x)
  · exact integrable_finsetSum _ fun i _ => (h i).2.2.2.1.const_mul (m i)
  · unfold meshStationary
    rw [integral_finsetSum _ (fun i _ => (h i).2.2.2.1.const_mul (m i))]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,(h i).2.2.2.2,mul_one]

end Glass
