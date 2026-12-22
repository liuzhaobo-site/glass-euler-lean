import Next.CrossLabel

noncomputable section
namespace Glass.Tilt

def spaceMap (X : Labels) (i : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1,flowX X i p)

def labelMap (X : Labels) (i : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1,foot (fun y => (X i (p.1,y)).1) p.2)

def profile (X : Labels) (i : Bool) (p : ℝ × ℝ) : ℝ :=
  (X i (labelMap X i p)).2

def pointArgs (z : Bool → ℝ × ℝ → ℝ) (i : Bool) (p : ℝ × ℝ) :=
  (p.2,z i p,z (!i) p)

variable {M : ℝ} {X : Labels}

theorem admissible.spaceMap_labelMap (hx : admissible M X) (i : Bool) (p : ℝ × ℝ) :
    spaceMap X i (labelMap X i p) = p := by
  exact Prod.ext rfl (foot_exact (D := fun y => (X i (p.1,y)).1)
    (fun x y => (hx i p.1 x y).1) p.2)

theorem admissible.labelMap_spaceMap (hx : admissible M X) (i : Bool) (p : ℝ × ℝ) :
    labelMap X i (spaceMap X i p) = p := by
  refine Prod.ext rfl ?_
  have h := foot_bound (D := fun y => (X i (p.1,y)).1)
    (fun x y => (hx i p.1 x y).1) (flowX X i p) p.2
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  simp only [flowX,sub_self,abs_zero,mul_zero] at h
  exact h

theorem admissible.profile_spaceMap (hx : admissible M X) (i : Bool) (p : ℝ × ℝ) :
    profile X i (spaceMap X i p) = (X i p).2 := by
  rw [profile,hx.labelMap_spaceMap]

theorem admissible.pointArgs_spaceMap (hx : admissible M X) (i : Bool) (p : ℝ × ℝ) :
    pointArgs (profile X) i (spaceMap X i p) = localArgs X i p := by
  rw [pointArgs,hx.profile_spaceMap]
  rfl

end Glass.Tilt

