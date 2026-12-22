import Next.TiltDirections
import Next.TiltInterval

open Set Filter
open scoped Topology
namespace Glass.Tilt

def strip (a b t T d r : ℝ) : Set Plane :=
  {p | p.1 ≤ b ∧ p.2 ∈ Icc (t-d*(p.1-a)) (T-r*(p.1-a))}

variable {a b t T d r : ℝ} {p : Plane}

theorem strip_compact (a b t T : ℝ) (hr : 0 < r) (hd : r < d) :
    IsCompact (strip a b t T d r) := by
  have h : strip a b t T d r =
      (fun z : Triple => (z.1,z.2.1)) '' slab a b t T d r := by
    ext p
    constructor
    · rintro ⟨hp,h₁,h₂⟩
      exact ⟨(p.1,p.2,p.2),⟨hp,h₁,le_rfl,h₂⟩,rfl⟩
    · rintro ⟨q,⟨hp,h₁,h₂,h₃⟩,rfl⟩
      exact ⟨hp,h₁,h₂.trans h₃⟩
  rw [h]
  exact (slab_compact a b t T hr hd).image (continuous_fst.prodMk continuous_snd.fst)

theorem strip_back (hp : p ∈ strip a b t T d r) (ht : t-d*(p.1-a) < p.2)
    {s : ℝ} (hs : |s| < r) :
    ∀ᶠ y in 𝓝[<] p.1, (y,tangent p.1 p.2 s y) ∈ strip a b t T d r := by
  have hc : Continuous (fun y : ℝ => t-d*(y-a)) := by fun_prop
  have h : Continuous (tangent p.1 p.2 s) := by unfold tangent; fun_prop
  have he : ∀ᶠ y in 𝓝 p.1, t-d*(y-a) < tangent p.1 p.2 s y :=
    hc.continuousAt.eventually_lt h.continuousAt (by simpa using ht)
  filter_upwards [mem_nhdsWithin_of_mem_nhds he,self_mem_nhdsWithin] with y hy hy'
  change y < p.1 at hy'
  refine ⟨hy'.le.trans hp.1,hy.le,?_⟩
  change p.2 + s*(y-p.1) ≤ T-r*(y-a)
  linarith only [hp.2.2, mul_lt_mul_of_pos_right (abs_lt.mp hs).1 (sub_pos.mpr hy')]

end Glass.Tilt
