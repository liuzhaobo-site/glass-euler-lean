import Next.EntropySufficient
import Next.SlabWeak
import Next.RangePairLimit

open Set MeasureTheory Filter
open scoped Topology
namespace Glass

theorem slab_admissible {γ L T A S : ℝ} {K : Set (ℝ × ℝ × ℝ)} {R : Set State}
    {δ B : ℕ → ℝ} {V : ℕ → Path} {U : Path}
    (hg : 1 < γ) (hK : IsCompact K) (hS : 0 ≤ S) (hc : IsCompact R)
    (hk : R ⊆ {u | Physical γ u}) (hv : ∀ n, CompactRange L T R (V n))
    (hu : CompactRange L T R U) (hd : Tendsto δ atTop (𝓝 0)) (hb : Tendsto B atTop (𝓝 0))
    (hf : ∀ n, SlabTrial γ L T (δ n) A (B n) S K (V n))
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => l1 L (V n t) (U t)) atTop (𝓝 0)) :
    Admissible γ L T U := by
  obtain ⟨σ,hσ,hlim⟩ := range_pair_limit (V := V) (U := U) hg hc hk
    (fun n => (hv n).1) hu.1
    (fun n => strip_range_mem (hv n).1 hc.measurableSet (hv n).2)
    (strip_range_mem hu.1 hc.measurableSet hu.2) ht
  apply admissible_of_tests hg hc hk hu
  intro E Q h φ hφ hp
  obtain ⟨C,_,H⟩ := slab_weak hg h hK hS hφ hp
  have hz : Tendsto (fun n => -(C * (δ n*A + B n) * T)) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero,mul_zero,neg_zero] using
      ((((hd.mul_const A).add hb).const_mul C).mul_const T).neg
  exact le_of_tendsto_of_tendsto (hz.comp hσ.tendsto_atTop) (hlim h hφ)
    (Eventually.of_forall fun n => H (hf (σ n)) (range_pair_integrable hg (hv _) hc hk h hφ))

end Glass
