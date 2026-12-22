import Paper.Sections.SortedSchedule
import Paper.Sections.SortedClock
import Paper.Sections.SortedData

/-! §§8–9. Forcing the launch, designation and generation formulas on each
branch. No time, target weight, separation, or residual is supplied. -/
noncomputable section
open Set Real MeasureTheory
open scoped Classical Matrix.Norms.Operator
namespace Glass.LeafTable
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {H γ c b : ℝ} {N n : ℕ} {κ : Type} [Fintype κ] {H₀ φ : ℝ → ℝ}
    {σ : Order H N n} {F : Run H N n κ} {x : Branch c b σ} {e : DyadicLabel N n ↪ κ}
    {τ : Fin (count H N n) → ℝ}

structure Laws (γ : ℝ) (H₀ φ : ℝ → ℝ) (e : DyadicLabel N n ↪ κ)
    (T : LaunchTable H N (DyadicLabel.principals e))
    (hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16))
    (σ : Order H N n) (F : Run H N n κ) (x : Branch c b σ) : Prop where
  raw : Raw γ e σ F x
  left : ∀ l, F.a.φ l = leafShape φ (meshWidth 0 N ^ 5)
  right : ∀ i, AcousticBand H 1 (F.d.X i) ∧ F.d.φ i = leafShape φ (meshWidth 0 N ^ 5)
  fixed : ∀ r, F.k.φ r = leafShape φ (2*meshWidth 0 N) ∧
    ∀ s ∈ Icc 0 H, F.k.X r s = meshCenter N r
  rule : LaunchRule H₀ (originalPayers σ F) T hw
  observed : F.Observables γ
  speed : ∀ t ∈ Icc 0 H, (∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) ∧ ∀ i, F.v t (ld i) ≤ 0
  launch : ∀ i ∉ DyadicLabel.principals e, ∀ᵐ t ∂volume.restrict (Icc (T.time i) H),
    F.v t (ld i) = -acousticC γ (log (pressure γ (F.U t (F.d.X i t))))
      (entropy γ (F.U t (F.d.X i t)))
  rows : MeshRows γ F H₀ (Equiv.refl _) (sortedTag σ) (DyadicLabel.indices e)
    (DyadicLabel.principals e)
  generators : MeshGenerators γ F H₀ (DyadicLabel.principals e)
  flow : ∀ᵐ t ∂dx H, CenterFlow F t
  wave : WaveMotion γ F H₀

theorem finish_grid (hg : 1 < γ) (hH : 0 ≤ H) (hφ : IsLeafKernel φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ : Type} [Fintype κ] {N n : ℕ} {σ : Order H N n} {F : Run H N n κ}
      {x : Branch c b σ} {e : DyadicLabel N n ↪ κ}
      {T : LaunchTable H N (DyadicLabel.principals e)}
      {hw : meshWidth 0 N ∈ Ioc (0:ℝ) (1/16)}
      {τ : Fin (count H N n) → ℝ},
    2^n ≤ N → Laws γ H₀ φ e T hw σ F x → Timed e F.d.X τ →
    GridMotion γ H₀ φ (preSlots (slots H N n) σ) (sortedTag σ)
      x.val.1 (finish H₀ φ e σ F x τ) := by

  obtain ⟨ε,hε,hl⟩ := sorted_launch (H₀ := H₀) hg hH
  refine ⟨ε,hε,?_⟩
  intro b hb c hc κ _ N n σ F x e T hw τ hN h ht
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hv := finish_valid (H₀ := H₀) hn hw.2 hφ h.raw ht
  have hlaunch := hl b hb c hc.2 h.raw hv h.rule h.launch
  have ho := h.observed
  refine ⟨Equiv.refl _,DyadicLabel.indices e,meshCenter N,(DyadicLabel.principals e)ᶜ,
    DyadicLabel.principals e,costs H₀ φ e F x.val.1.val,?_,?_,?_,h.raw.sorted,
    h.raw.principal,⟨ho.matrix,ho.xa,ho.ma,ho.xd,ho.md,ho.xk,ho.massK,ho.vel,ho.field⟩,
    h.speed,⟨h.generators.left,h.generators.right⟩,h.flow,h.wave,hlaunch,
    ⟨(payIndex (slots H N n) σ).trans (compEquiv H N n).symm⟩⟩
  · exact sorted_schedule hN hφ h.raw h.rule ht rfl h.left h.right h.fixed
  · filter_upwards [h.rows] with t hh
    filter_upwards [hh] with y hy
    obtain ⟨hf,hz,hD,A,B,C,u,v,w,he,hw',hd⟩ := hy
    exact ⟨hf,hz,hD,A,B,C,u,v,w,he,fun p =>
      ⟨(hw' p).ad,(hw' p).ak,(hw' p).kd⟩,hd⟩
  · exact (finish_cost (H₀:=H₀) (φ:=φ) (F:=F) (x:=x) (e:=e) (τ:=τ)).1

end Glass.LeafTable
