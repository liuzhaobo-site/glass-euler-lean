import Paper.Sections.FirstPass
import Paper.Sections.EdgeThreshold

/-! §§8.3, 9.1. Follow the left edges of principal d waves of the same
radius. Once separated at time zero they keep half their initial gap.
Repeated references to a single label are allowed. -/
noncomputable section
open Set MeasureTheory
namespace Glass

variable {ι κ ν : Type} [Fintype ι] [Fintype ν]
    {H γ V : ℝ} {N n : ℕ} {F : MeshRun ι κ ν N n H} {S : Finset κ}

/-- The edge law is imposed only when the two supports do not overlap
in their interiors. Derivatives refer to the actual d trajectories. -/
def PrincipalEdges (γ : ℝ) (F : MeshRun ι κ ν N n H) (S : Finset κ) (V : ℝ) : Prop :=
  let w := meshWidth 0 N
  ∀ i j : S, F.d.X i 0 < F.d.X j 0 →
    ∀ᵐ t ∂volume.restrict (Icc 0 H), 2*w^5 ≤ F.d.X j t - F.d.X i t →
      ∃ v u : ℝ, HasDerivAt (F.d.X i) v t ∧ HasDerivAt (F.d.X j) u t ∧
        |v| ≤ 3/2 ∧ |u| ≤ 3/2 ∧
        EdgeEvolution γ (-1) V (F.d.X i t - w^5) (F.d.X j t - w^5) v u
          (fun x => bandDensity F.a.X F.a.m F.a.φ t x + bandDensity F.k.X F.k.m F.k.φ t x)

theorem PrincipalEdges.separated (he : PrincipalEdges γ F S V) (hg : 1 < γ)
    (hH : 0 ≤ H) (hv : V ≤ 1/24) (ha : F.a.total H ≤ 2*V) (hk : F.k.total H ≤ 2*V)
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (hstart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meshWidth 0 N < |F.d.X i 0 - F.d.X j 0|) :
    ∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
      (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t := by
  intro t ht a b hab
  by_cases heq : a.val = b.val
  · simp [heq]
  let w := meshWidth 0 N
  let Y (i : S) (s : ℝ) := F.d.X i s - w^5
  have hw' : 0 < w := hw.1
  have hsmall : w^5 ≤ w*(1/16)^4 := by
    rw [show w^5 = w*w^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2 4) hw.1.le
  have hd : w < F.d.X b 0 - F.d.X a 0 := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
      hstart b b.property a a.property (Ne.symm heq)
  have gap (s : ℝ) : Y b s - Y a s = F.d.X b s - F.d.X a s := by
    unfold Y
    ring
  have h₀ : 2*w^5 < (Y b 0 - Y a 0)/2 := by
    rw [gap]
    linarith only [hw', hsmall, hd]
  have hl (i : S) : LipschitzOnWith (F.d.A i) (Y i) (Icc 0 H) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa only [Y, Real.dist_eq, sub_sub_sub_cancel_right] using
      (F.d.lip i).dist_le_mul x hx y hy
  have hs : InSpeedBand H .d (Y a) := by
    filter_upwards [F.d.speed a] with s h
    obtain ⟨u,hu,hu'⟩ := h
    exact ⟨u,hu,hu'.sub_const _⟩
  rw [← gap, ← gap]
  refine edge_threshold F.a F.k hg (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
    (i := .d) (by intro e; cases e) (by intro e; cases e) hH hv ha hk
    (hl a) (hl b) hs (by positivity) h₀ ?_ t ht
  filter_upwards [he a b (sub_pos.mp (hw'.trans hd))] with s h
  intro hgap
  obtain ⟨v,u,hv',hu,hv₁,hu₁,hE⟩ := h (by rwa [gap] at hgap)
  exact ⟨v,u,hv'.sub_const _,hu.sub_const _,hv₁,hu₁,hE⟩

end Glass
