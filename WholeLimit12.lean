import ClockMetric12

/-! Completion of genuine whole-line trajectories. The state is the L¹
class of the displacement from the constant gas. Arbitrary positive
or zero subintervals of actual runs enter the same completion. -/
noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12 MixedGrid12

abbrev Data := ℝ →₁[(volume : Measure ℝ)] State

def data (γ : ℝ) (f : Profile) : Data := by
  classical
  exact if h : Integrable (fun x => f x - reference γ) then h.toL1 _ else 0

theorem data_ae {γ : ℝ} {f : Profile} (h : Integrable (fun x => f x - reference γ)) :
    data γ f =ᵐ[volume] fun x => f x - reference γ := by
  rw [data,dite_eq_left h]
  exact h.coeFn_toL1

theorem data_dist {γ : ℝ} {f g : Profile}
    (h : Integrable (fun x => f x - reference γ))
    (h' : Integrable (fun x => g x - reference γ)) :
    dist (data γ f) (data γ g) = whole f g := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [data_ae h,data_ae h'] with x hx hy
  simp only [dist_eq_norm,hx,hy,sub_sub_sub_cancel_right]

variable {γ X H T r s t : ℝ} {K : Set Point} {f g : Data}

structure Fragment (γ X H : ℝ) (K : Set Point) (r : ℝ) (f : Data) where
  U : ℕ → Path
  u : ℕ → ℝ
  δ : ℕ → ℝ
  B : ℕ → ℝ
  actual : ∀ n, Actual γ X H (δ n) (B n) K (U n)
  left : ∀ n, 0 ≤ u n
  right : ∀ n, u n+r ≤ 8
  err : Tendsto (fun n => δ n+B n) atTop (𝓝 0)
  initial : Tendsto (fun n => data γ (U n (u n))) atTop (𝓝 f)

namespace Fragment
variable (a : Fragment γ X H K r f) (b : Fragment γ X H K s g)

def atTime (t : ℝ) (n : ℕ) : Data := data γ (a.U n (a.u n+t))

theorem int (ht : t ∈ Icc 0 r) (n : ℕ) :
    Integrable (fun x => a.U n (a.u n+t) x - reference γ) :=
  (a.actual n).integrable_shift _ ⟨add_nonneg (a.left n) ht.1,
    (add_le_add_right ht.2 _).trans (a.right n)⟩

theorem compare (h : Later γ H K T) (ht : t ∈ Icc 0 r) (ht' : t ∈ Icc 0 s)
    (i j : ℕ) :
    dist (a.atTime t i) (b.atTime t j) ≤ T*(dist (a.atTime 0 i) (b.atTime 0 j) +
      (a.δ i+a.B i) + (b.δ j+b.B j)) := by
  unfold atTime
  rw [data_dist (a.int ht i) (b.int ht' j),
    data_dist (a.int (left_mem_Icc.mpr (ht.1.trans ht.2)) i)
      (b.int (left_mem_Icc.mpr (ht'.1.trans ht'.2)) j),add_zero,add_zero]
  exact h (a.actual i) (b.actual j) _ _ _ (a.left i) (b.left j) ht.1
    ((add_le_add_right ht.2 _).trans (a.right i))
    ((add_le_add_right ht'.2 _).trans (b.right j))

theorem at_zero : Tendsto (a.atTime 0) atTop (𝓝 f) := by
  change Tendsto (fun n => data γ (a.U n (a.u n+0))) atTop (𝓝 f)
  simpa only [add_zero] using a.initial

theorem limit (hT : 0 < T) (h : Later γ H K T) (ht : t ∈ Icc 0 r) :
    ∃ y, Tendsto (a.atTime t) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he : Tendsto (fun n => T*(dist (a.atTime 0 n) f + (a.δ n + a.B n))) atTop (𝓝 0) := by
    simpa using ((a.at_zero.dist (tendsto_const_nhds (x := f))).add a.err).const_mul T
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,?_⟩
  intro i hi j hj
  have h₁ := hN i hi
  have h₂ := hN j hj
  change T*(dist (a.atTime 0 i) f + (a.δ i + a.B i)) < ε/2 at h₁
  change T*(dist (a.atTime 0 j) f + (a.δ j + a.B j)) < ε/2 at h₂
  have hz := dist_triangle_right (a.atTime 0 i) (a.atTime 0 j) f
  exact (a.compare a h ht ht i j).trans_lt (by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hz hT.le])

theorem stable (h : Later γ H K T) (ht : t ∈ Icc 0 r) (ht' : t ∈ Icc 0 s)
    {y z : Data} (hy : Tendsto (a.atTime t) atTop (𝓝 y))
    (hz : Tendsto (b.atTime t) atTop (𝓝 z)) :
    dist y z ≤ T*dist f g := by
  have hl := (((a.at_zero.dist b.at_zero).add a.err).add b.err).const_mul T
  simp only [add_zero] at hl
  exact le_of_tendsto_of_tendsto' (hy.dist hz) hl (fun i => a.compare b h ht ht' i i)

end Fragment
end Glass.Cauchy12
