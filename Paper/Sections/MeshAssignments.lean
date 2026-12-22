import Paper.Sections.MeshPlan
import Paper.Sections.JointHit

/-! §§8.1,8.5. Prescribed hit data before the joint position and mass update.
The assigned hit locations are imposed on the trajectories only at a fixed point. -/
open MeasureTheory Set Real
namespace Glass

variable {ι κ ν : Type} {H : ℝ}
    {a : TrialBand ι .a H} {d : TrialBand κ .d H} {k : TrialBand ν .k H}
    {P : ℝ → ℝ → CrossingBook ι κ ν}

structure AssignedAt (d : TrialBand κ .d H) (P : CrossingBook ι κ ν)
    (c : ν → ℝ) (J : Finset ι) (w s x : ℝ) (τ y : ι → ℝ) : Prop where
  inside : ¬ Silent P → x ∈ Icc (-1:ℝ) 2
  cell : ¬ Silent P → |x-c P.dest| ≤ w/2
  launch : ¬ Silent P → ∀ i, 0 < P.w i → ∃ t ∈ Icc 0 H, s ∈ Ico t (t+w) ∧
    d.X i t ∈ Icc (c P.dest-2*√w) (c P.dest-√w)
  payer : ¬ Silent P → ∀ r, P.payer r ∈ J ∧ s ∈ Ico (τ (P.payer r)) (τ (P.payer r)+w) ∧
    τ (P.payer r) ∈ Icc 0 H ∧ y (P.payer r) = c r-2*√w

structure MeshAssignments (a : TrialBand ι .a H) (d : TrialBand κ .d H) (k : TrialBand ν .k H)
    (P : ℝ → ℝ → CrossingBook ι κ ν) (c : ν → ℝ) (J : Finset ι) (O : Finset κ)
    (φ : ℝ → ℝ) (w : ℝ) (τ y : ι → ℝ) : Prop where
  kernel : IsLeafKernel φ
  small : w ∈ Ioc (0:ℝ) (1/16)
  left : ∀ l, AcousticBand H (-1) (a.X l) ∧ a.φ l = leafShape φ (w^5)
  right : ∀ i, AcousticBand H 1 (d.X i) ∧ d.φ i = leafShape φ (w^5)
  stationary : ∀ r, k.m r 0 = 0 ∧ k.φ r = leafShape φ (2*w) ∧ ∀ s ∈ Icc 0 H, k.X r s = c r
  ordinary : ∀ i ∈ O, d.m i 0 = 0
  target : ∀ l ∉ J, τ l ∈ Icc 0 H ∧ y l ∈ Icc (-1:ℝ) 2 ∧ |τ l-H/2| ≤ 200
  principal : ∀ i ∉ O, CenterHit H (d.X i)
  routing : ∀ᵐ s ∂volume.restrict (Icc 0 H), ∀ᵐ x, AssignedAt d (P s x) c J w s x τ y

variable {c : ν → ℝ} {J : Finset ι} {O : Finset κ} {φ : ℝ → ℝ} {w : ℝ} {τ y : ι → ℝ}

theorem MeshAssignments.plan (hm : MeshAssignments a d k P c J O φ w τ y)
    (hf : ∀ l, a.X l (τ l) = y l) : MeshPlan a d k P c J O φ w := by
  refine ⟨hm.kernel, hm.small, hm.left, hm.right, hm.stationary, hm.ordinary, ?_, hm.principal, ?_⟩
  · intro l hl
    obtain ⟨ht,hy,hw⟩ := hm.target l hl
    exact ⟨τ l,ht,(hf l).symm ▸ hy,hw⟩
  filter_upwards [hm.routing] with s hs
  filter_upwards [hs] with x hx
  refine ⟨hx.inside,hx.cell,hx.launch,?_⟩
  intro h r
  obtain ⟨hj,hs',ht,hy⟩ := hx.payer h r
  exact ⟨hj,τ ((P s x).payer r),ht,hs',hitUpdate_fixed.mpr ((hf _).trans hy)⟩

theorem MeshAssignments.of_fixed [Fintype κ] [Fintype ν] (hm : MeshAssignments a d k P c J O φ w τ y)
    (hf : jointHit a P J τ y = ((fun l => a.X l 0),fun j : J => a.m j 0)) :
    MeshPlan a d k P c J O φ w ∧ ∀ l ∈ J, a.m l 0 = compUpdate P H l := by
  obtain ⟨hx,hb⟩ := jointHit_fixed.mp hf
  exact ⟨hm.plan hx,hb⟩

end Glass
