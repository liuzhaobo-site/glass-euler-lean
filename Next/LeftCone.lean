import Next.TiltMaximum
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
namespace Glass.Tilt

def leftCone (a b T V : ℝ) : Set Plane :=
  {p | p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc (a+V*p.1) b}

variable {a b T V : ℝ}

theorem leftCone_compact (hv : 0 ≤ V) : IsCompact (leftCone a b T V) := by
  have hc : IsClosed (leftCone a b T V) := by
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (continuous_const.add (continuous_const.mul continuous_fst))
        continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  refine (isCompact_Icc (a := (0,a)) (b := (T,b))).of_isClosed_subset hc ?_
  intro p hp
  exact ⟨⟨hp.1.1,(le_add_of_nonneg_right (mul_nonneg hv hp.1.1)).trans hp.2.1⟩,
    hp.1.2,hp.2.2⟩

theorem leftCone_in {p : Plane} {v : ℝ} (hp : p ∈ leftCone a b T V) (ht : 0 < p.1)
    (hv : v ∈ Icc 0 V) :
    ∀ᶠ t in 𝓝[<] p.1, (t,p.2+v*(t-p.1)) ∈ leftCone a b T V := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),self_mem_nhdsWithin]
    with t ht₀ ht₁
  have hl : t < p.1 := ht₁
  have h₀ : 0 < t := ht₀
  have hdiff := mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hl.le)
  refine ⟨⟨h₀.le,hl.le.trans hp.1.2⟩,?_,?_⟩
  · change a+V*t ≤ p.2+v*(t-p.1)
    linarith only [hdiff,hp.2.1]
  · exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hv.1 (sub_nonpos.mpr hl.le))).trans hp.2.2

end Glass.Tilt

