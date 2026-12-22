import DomainClosed12
import EulerWindows12
import WholeTime12
import SeedDomain12

/-! Local Cauchy semigroup for the Euler construction. All existence,
uniqueness and continuity statements refer to the completion of the
actual approximation scheme, on its time-dependent domain. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12

structure LocalFlow (γ X H T C D η : ℝ) (K : Set Point) : Prop where
  seed_mem : ∀ f, Near X (reference γ) η f → Domain γ X H K 8 (seed γ X f)
  closed : ∀ r, IsClosed {f | Domain γ X H K r f}
  restrict : ∀ {f r t}, Domain γ X H K r f → t ∈ Icc 0 r → Domain γ X H K t f
  identity : ∀ {f r}, Domain γ X H K r f → op γ X H K 0 f = f
  compose : ∀ {s t f}, 0 ≤ s → 0 ≤ t → Domain γ X H K (s+t) f →
    Domain γ X H K t (op γ X H K s f) ∧
      op γ X H K (s+t) f = op γ X H K t (op γ X H K s f)
  stable : ∀ {f g t}, Domain γ X H K t f → Domain γ X H K t g →
    dist (op γ X H K t f) (op γ X H K t g) ≤ T*dist f g
  time : ∀ {f r}, Domain γ X H K r f → ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r,
    dist (op γ X H K t f) (op γ X H K s f) ≤ D*H* |t-s|
  converges : ∀ {f r} (a : Fragment γ X H K r f) (ε : ℝ), 0 < ε →
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 r, dist (a.atTime t n) (op γ X H K t f) < ε
  unique : ∀ {r} (S : ℝ → Data → Data),
    (∀ (g : Data) (a : Fragment γ X H K r g),
      Tendsto (a.atTime r) atTop (𝓝 (S r g))) →
    ∀ f, Domain γ X H K r f → S r f = op γ X H K r f
  admissible : EulerWindows γ X H (C*H) K

theorem local_semigroup {γ : ℝ} (hg : 1 < γ) :
    ∃ (K : Set Point) (H T C D η : ℝ), IsCompact K ∧ 0 < H ∧ 0 < T ∧
      0 < C ∧ 0 < D ∧ 0 < η ∧ ∀ X : ℝ, 0 < X → LocalFlow γ X H T C D η K := by
  let K := Metric.closedBall (base γ) 1
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨d,ε,hbox⟩ := box hg hk
    (mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) Metric.ball_subset_closedBall)
  obtain ⟨R,C,hR,hC,hw⟩ := windows hg hk
  obtain ⟨r,hr,hl⟩ := MixedGrid12.small_later hg hk
  let H := min r R
  have hH : 0 < H := lt_min hr hR
  obtain ⟨T,hT,h⟩ := hl H hH (min_le_left _ _)
  obtain ⟨D,hD,ht⟩ := operator_time hg hk
  obtain ⟨η,hη,hf⟩ := domains hg hk hbox hH
  refine ⟨K,H,T,C,D,η,hk,hH,hT,hC,hD,hη,?_⟩
  intro X hX
  exact ⟨hf X hX,domain_closed _ _ _ _,fun {_ _ _} h ht => h.cut ht,
    fun {_ _} => op_zero hT h,fun {_ _ _} => op_add hT h,fun {_ _ _} => op_lipschitz hT h,
    fun {_ _} => ht H T hT h,fun {_ _} a => a.uniform hT h,
    fun {_} _ hs _ hdom => determined hT h hs hdom,hw H T X hH (min_le_right _ _) hT h⟩

end Glass.Cauchy12
