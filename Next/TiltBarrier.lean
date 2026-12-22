import Next.TiltExtrema
import Next.TiltPenalty
import Next.TiltSlab

noncomputable section
open Real Filter Set
open scoped Topology
namespace Glass.Tilt

abbrev Triple := ℝ × ℝ × ℝ

def incr (f : Plane → ℝ) (p : Triple) := f (p.1,p.2.2) - f (p.1,p.2.1)

def barrier (σ m ε L : ℝ) (f : Plane → ℝ) (p : Triple) :=
  σ*(incr f p - m*(p.2.2-p.2.1)) - ε*exp (L*p.1)*(p.2.2-p.2.1)

def tangent (x t s y : ℝ) := t+s*(y-x)

@[simp] theorem tangent_at (x t s : ℝ) : tangent x t s x = t := by simp [tangent]

theorem tangent_deriv (x t s : ℝ) : HasDerivAt (tangent x t s) s x := by
  have h := (((hasDerivAt_id' x).sub_const x).const_mul s).const_add t
  rw [mul_one] at h
  exact h

variable {σ m ε L a b t T d r A B u v : ℝ} {p : Triple} {W : Bool → Plane → ℝ}

theorem first_interior {i : Bool} (hp : p ∈ slab a b t T d r)
    (he : 0 < ε) (hpos : 0 < barrier σ m ε L (W i) p)
    (hmax : ∀ z ∈ slab a b t T d r, barrier σ m ε L (W i) z ≤ barrier σ m ε L (W i) p)
    (hb : t-d*(p.1-a) = p.2.1 →
      ∃ w, HasDerivAt (fun y => W i (p.1,y)) w p.2.1 ∧ σ*(w-m) ≤ 0) :
    t-d*(p.1-a) < p.2.1 ∧ p.2.1 < p.2.2 := by
  have ht : p.2.1 < p.2.2 := by
    refine lt_of_le_of_ne hp.2.2.1 ?_
    intro h
    simp [barrier,incr,h] at hpos
  refine ⟨lt_of_le_of_ne hp.2.1 ?_,ht⟩
  intro h
  obtain ⟨w,hw,hs⟩ := hb h
  have hgap := (hasDerivAt_id' p.2.1).const_sub p.2.2
  have hder := (((hw.const_sub (W i (p.1,p.2.2))).sub (hgap.const_mul m)).const_mul σ).sub
    (hgap.const_mul (ε*exp (L*p.1)))
  have hneg := right_down hder (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
      with y hy hy'
    exact hmax (p.1,y,p.2.2) ⟨hp.1,hp.2.1.trans (le_of_lt hy),le_of_lt hy',hp.2.2.2⟩)
  linarith only [hneg,hs,mul_pos he (exp_pos (L*p.1))]

theorem along_drop {i : Bool} (he : 0 < ε) (ha : A ≤ 0) (hb : 0 ≤ B) (hm : m ≤ 0)
    (ht : p.2.1 < p.2.2) (hl : -(L*(p.2.2-p.2.1)) < v-u)
    (hs : v-u = -B*(incr (W i) p-incr (W (!i)) p))
    (ho : barrier σ m ε L (W (!i)) p ≤ barrier σ m ε L (W i) p)
    (h₁ : HasDerivAt (fun x => W i (x,tangent p.1 p.2.1 u x))
      (A*(W i (p.1,p.2.1)-W (!i) (p.1,p.2.1))) p.1)
    (h₂ : HasDerivAt (fun x => W i (x,tangent p.1 p.2.2 v x))
      (A*(W i (p.1,p.2.2)-W (!i) (p.1,p.2.2))) p.1) :
    ∃ D : ℝ, D < 0 ∧ HasDerivAt
      (fun x => barrier σ m ε L (W i) (x,tangent p.1 p.2.1 u x,tangent p.1 p.2.2 v x))
      D p.1 := by
  have hh := (tangent_deriv p.1 p.2.2 v).sub (tangent_deriv p.1 p.2.1 u)
  have hd := (((h₂.sub h₁).sub (hh.const_mul m)).const_mul σ).sub
    ((((hasDerivAt_id' p.1).const_mul L).exp.const_mul ε).mul hh)
  refine ⟨_,?_,hd⟩
  have hx := penalty_drop ha hb hm he (sub_pos.mpr ht) hl hs ho
  simp only [Pi.sub_apply,tangent_at,mul_one]
  unfold incr at hx
  linarith only [hx]

end Glass.Tilt
