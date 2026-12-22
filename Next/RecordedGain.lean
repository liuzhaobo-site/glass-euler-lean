import Next.WindowEntropy
import Next.EntropyDifference

open MeasureTheory Filter Set Metric
open scoped Topology
namespace Glass

/-- One stopped history at one resolution. Spatial coordinates of the
graph and entropy rows are normalized to the unit window. -/
def RecordedGain (γ L R T W B : ℝ) (f g : Profile) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : DecidableEq ι) (_ : DecidableEq κ)
    (A : ShockGraph ι) (D : ShockGraph κ) (P : EntropyRows),
    (∀ i, 0 < A.l i → A.x (A.dst i) ≤ A.x i) ∧
    (∀ i, 0 < D.l i → D.x i ≤ D.x (D.dst i)) ∧
    A.births + D.births ≤ R ∧ P.Valid γ T W B ∧ P.MovingMatch A D ∧
    ∀ᵐ y ∂dx 1, P.changeS y = entropy γ (g (L*y)) - entropy γ (f (L*y))

theorem recorded_gain_limit {γ L ρ R T W : ℝ} {p : State} {f g : Profile}
    {u v : ℕ → Profile} {B : ℕ → ℝ}
    (hg : 1 < γ) (hL : 0 < L) (hr : 0 < ρ)
    (hk : closedBall p ρ ⊆ {a | Physical γ a})
    (hf : Near L p ρ f) (hj : Near L p ρ g)
    (hu : ∀ n, Near L p ρ (u n)) (hv : ∀ n, Near L p ρ (v n))
    (hs : Tendsto (fun n => l1 L (u n) f) atTop (𝓝 0))
    (ht : Tendsto (fun n => l1 L (v n) g) atTop (𝓝 0))
    (hb : ∀ n, 0 ≤ B n) (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ n, RecordedGain γ L R T W (B n) (u n) (v n)) :
    EntropyApprox γ R T W (fun y => f (L*y)) (fun y => g (L*y)) := by
  unfold RecordedGain at h
  choose ι κ fi fk di dk A D P ha hd hjump hp hm he using h
  refine ⟨ι,κ,fi,fk,di,dk,A,D,P,B,ha,hd,hjump,hb,hB,hp,hm,?_⟩
  obtain ⟨hi,h₁⟩ := window_entropy hg hL hr hk hj hv ht
  obtain ⟨hi',h₂⟩ := window_entropy hg hL hr hk hf hu hs
  dsimp only
  refine entropy_difference (c := fun n => (P n).changeS)
    (d := fun y => entropy γ (g (L*y)) - entropy γ (f (L*y))) hi hi' h₁ h₂ ?_
  intro n
  filter_upwards [he n] with y hy
  rw [hy]
  ring

end Glass
