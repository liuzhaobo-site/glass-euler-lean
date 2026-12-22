import Next.SlabProfile
import Next.SlabIntegrable
import Paper.Sections.CutWeak

open Set MeasureTheory
namespace Glass

def SlabMatch (γ L l r : ℝ) (U : Path) (b : SlabData) : Prop :=
  ∀ t ∈ Icc l r, Monotone (slabPos b t) ∧ SliceEq L (U t) (slabProfile γ b t)

theorem slab_balance {γ L T l r : ℝ} {E Q : State → ℝ} {φ : Test} {U : Path}
    (hφ : IsTest L T φ) (hr : Icc l r ⊆ Icc (0:ℝ) T) (ho : l ≤ r)
    (hi : IntegrableOn (weakFn U E Q φ) (strip L T))
    {b : SlabData} (hm : SlabMatch γ L l r U b) :
    (∫ z in Ioo l r ×ˢ Ioo (0:ℝ) L, weakFn U E Q φ z) =
      sectionValue L U E φ r - sectionValue L U E φ l -
      ∑ i : Fin b.m, fluxLoss E Q (b.s i) (slabState γ b i.val) (slabState γ b (i.val+1)) *
        ∫ t in Ioo l r, φ (t,b.a i+b.s i*t) := by
  let w := fun F : State → ℝ => F (slabState γ b b.m)
  have he (t : ℝ) (ht : t ∈ Icc l r) :
      sectionValue L U E φ t =
      ∫ x in Ioo (0:ℝ) L, slabSum (w E) (slabJump γ b E) b.s b.a t x * φ (t,x) := by
    apply integral_congr_ae
    filter_upwards [(hm t ht).2] with x hx
    rw [hx, slab_reconstruction γ b E t (hm t ht).1]
  have hj := slab_sum_integrable hφ hr ho (w E) (w Q)
    (slabJump γ b E) (slabJump γ b Q) b.s b.a
  refine (slab_congr (hi.mono_set (slab_subset hr ho)) hj ?_).trans ?_
  · intro t ht
    obtain ⟨hs,hu⟩ := hm t (Ioo_subset_Icc_self ht)
    filter_upwards [hu] with x hx
    simp only [weakFn,hx,slab_reconstruction γ b E t hs,slab_reconstruction γ b Q t hs,w]
  rw [slab_row_integral hφ hr ho,he r (right_mem_Icc.mpr ho),he l (left_mem_Icc.mpr ho),
    sub_eq_add_neg (_ - _), ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold slabJump fluxLoss
  ring

end Glass
