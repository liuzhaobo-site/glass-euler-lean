import Next.TiltBarrier

open Real Set Filter
open scoped Topology
namespace Glass.Tilt

variable {σ m L a b t T d r : ℝ} {W : Bool → Plane → ℝ}

theorem increments (hr : 0 < r) (hd : r < d) (hm : m ≤ 0)
    (hc : ∀ i, ContinuousOn (incr (W i)) (slab a b t T d r))
    (hb : ∀ i, ∀ p ∈ slab a b t T d r, t-d*(p.1-a) = p.2.1 →
      ∃ w, HasDerivAt (fun y => W i (p.1,y)) w p.2.1 ∧ σ*(w-m) ≤ 0)
    (he : ∀ i, ∀ p ∈ slab a b t T d r, t-d*(p.1-a) < p.2.1 → p.2.1 < p.2.2 →
      ∃ A B u v : ℝ, A ≤ 0 ∧ 0 ≤ B ∧ |v| < r ∧
        -(L*(p.2.2-p.2.1)) < v-u ∧ v-u = -B*(incr (W i) p-incr (W (!i)) p) ∧
        HasDerivAt (fun x => W i (x,tangent p.1 p.2.1 u x))
          (A*(W i (p.1,p.2.1)-W (!i) (p.1,p.2.1))) p.1 ∧
        HasDerivAt (fun x => W i (x,tangent p.1 p.2.2 v x))
          (A*(W i (p.1,p.2.2)-W (!i) (p.1,p.2.2))) p.1) :
    ∀ i, ∀ p ∈ slab a b t T d r, σ*(incr (W i) p - m*(p.2.2-p.2.1)) ≤ 0 := by
  intro j z hz
  apply penalty_limit (L := L) (x := z.1)
  intro ε hε
  change barrier σ m ε L (W j) z ≤ 0
  by_contra! hpos
  have hcont (i) : ContinuousOn (barrier σ m ε L (W i)) (slab a b t T d r) := by
    have hc' := hc i
    unfold barrier
    fun_prop
  obtain ⟨i,p,hp,hp',hmax⟩ :=
    pair_max (F := fun i => barrier σ m ε L (W i)) (slab_compact a b t T hr hd) hcont hz hpos
  obtain ⟨ha,ht⟩ := first_interior hp hε hp' (hmax i) (hb i p hp)
  obtain ⟨A,B,u,v,hA,hB,hv,hl,hs,h₁,h₂⟩ := he i p hp ha ht
  obtain ⟨D,hneg,hder⟩ := along_drop hε hA hB hm ht hl hs (hmax (!i) p hp) h₁ h₂
  apply hneg.not_ge
  apply left_up hder
  filter_upwards [slab_back (u := u) hp ha ht hv] with y hy
  rw [tangent_at,tangent_at]
  exact hmax i _ hy

end Glass.Tilt
