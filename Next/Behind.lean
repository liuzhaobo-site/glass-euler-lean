import Next.TiltFinite
import Next.TraceRectangle
import Next.TiltSpatial

noncomputable section
open Set Real MeasureTheory
namespace Glass.ForwardGrid

variable {γ b c d r R : ℝ} {n : ℕ} {G : ForwardGrid n c b} {a : G.Input}
    {q v : Tilt.Plane → ℝ}

def Input.behind (γ : ℝ) (a : G.Input) (q v : Tilt.Plane → ℝ) (u : ℝ) : Profile :=
  fun x => gasState γ (q (u,x)) (v (u,x)) (a.S x - a.z)

def Behind (hg : 1 < γ) (a : G.Input) (q v : Tilt.Plane → ℝ) (d r : ℝ) : Prop :=
  (∀ x, (q (4+d*(1-x),x),v (4+d*(1-x),x)) = outgoingPair hg (a.param x)) ∧
  ∀ x ∈ Icc (1-4/(d-r)) (1:ℝ), ∀ y ∈ Icc (4+d*(1-x)) (8+d*(1-x)),
    Tilt.SmoothAt γ q v (fun z => a.S z-a.z) (x,y) ∧
      1 / Tilt.sound γ q (fun z => a.S z-a.z) (x,y) < r

theorem Ready.left_pair (h : G.Ready R a) (hg : 1 < γ) {x : ℝ} (hx : x ≤ -1/4) :
    outgoingPair hg (a.param x) = outgoingPair hg (a.param (-1/4)) := by
  have hl : -1/4 ≤ (3/4)/(n+1:ℝ) :=
    le_trans (by norm_num : (-1:ℝ)/4 ≤ 0) (by positivity)
  rw [Input.param,Input.param,middleInterp_left _ (hx.trans hl),middleInterp_left _ hl,
    h.2.2.2.1 x hx]

theorem Behind.terminal_slice {hg : 1 < γ} (he : Behind hg a q v d r) (h : G.Ready R a)
    (hr : 0 < r) (hrd : r < d) (hd : d ≤ 1) :
    ∃ Q V : ℝ, SliceEq 1 (a.behind γ q v 8)
      (fun x => gasState γ Q V (a.S x-a.z)) := by
  let U := outgoingPair hg (a.param (-1/4))
  have ht : Antitone (fun z => a.S z-a.z) := fun _ _ hxy =>
    sub_le_sub (h.2.2.1 hxy) le_rfl
  have hleft (x : ℝ) (hx : x ≤ -1/4) :
      q (4+d*(1-x),x) = U.1 ∧ v (4+d*(1-x),x) = U.2 := by
    have hh := (he.1 x).trans (h.left_pair hg hx)
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  have hc := Tilt.finite_terminal hg hr hrd hd ht (fun x hx u hu =>
    ⟨(he.2 x hx u hu).1.1,(he.2 x hx u hu).2⟩) hleft
  refine ⟨U.1,U.2,?_⟩
  unfold SliceEq dx
  filter_upwards [ae_restrict_mem measurableSet_Ioo]
    with x hx
  obtain ⟨hq,hv⟩ := hc x (Ioo_subset_Icc_self hx) 8
    ⟨by linarith only [hx.2,hd],le_rfl⟩
  simp only [Input.behind,hq,hv]

end Glass.ForwardGrid
