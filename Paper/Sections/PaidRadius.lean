import Paper.Sections.MeshAmount
import Paper.Sections.RunBracket
import Paper.Sections.FirstUnpaid

/-! §9.2. The radius is half of the actual acoustic-stationary
mixing bracket at the same space-time point. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


def paidRadius {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
    (γ : ℝ) (F : MeshRun ι κ ν N n H) (r : Fin (10*N) → ν)
    (u : Fin (10*N)) (l : ι) (t x : ℝ) :=
  ‖mixB (stateMatrix γ (F.U t x) 0 0) (fun i => bandsQ F.a F.d F.k t i x)
    (F.v t) (F.R t) (la l) (lk (r u))‖ / 2

theorem paid_radius (hg : 1 < γ) (hH : 512 ≤ H) (G C : ℝ) (hC : 0 < C) :
    ∃ ε c₁ : ℝ, 0 < ε ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
      {J : Finset ι} {tag : CellTag ι N n} {F : MeshRun ι κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ} {w : ℕ → Fin (10*N) → ℝ},
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → ShareBound G c b F w →
      ∀ j : Fin (n+1), ∀ u, ∀ t ∈ Icc 0 H,
        F.d.X (i j u) t < meshCenter N u - meshWidth 0 N →
        ∀ x ∈ meshCell 0 N u.val,
        ∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3 →
        C*F.a.labelDensity t x l*w j.val u/meshWidth 0 N ≤ paidRadius γ F r u l t x := by
  obtain ⟨η,D,A,hη,hD,hA,hm⟩ := mesh_amount hg (show reference γ 1 = 0 from rfl) hH G
  obtain ⟨δ,a,hδ,ha,hr⟩ := run_bracket hg (by linarith : 0 ≤ H)
  refine ⟨min η δ,min 1 ((a*D/(2*C))^2),by positivity,by positivity,min_le_left _ _,?_⟩
  intro b hb c hc ι κ ν _ _ _ N n J tag F W z r i y O φ w hN hv ha' hi hz hs j u t ht hpass x hx l hl
  obtain ⟨hη',hδ'⟩ := le_min_iff.mp hb.2
  obtain ⟨hc',hsmall⟩ := le_min_iff.mp hc.2
  have h₁ := hm b ⟨hb.1,hη'⟩ c ⟨hc.1,hc'⟩ hN hv ha' hi hz hs j u t ht hpass x hx
  have h₂ := hr b ⟨hb.1,hδ'⟩ c ⟨hc.1,hc'⟩ hv t ht x l (r u) hl
  have hq := F.a.density_pos ht x l
  have hw := div_nonneg (hs.nonneg _ j.isLt.le u) (mesh_width_pos 0 hN).le
  unfold paidRadius
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    _ = F.a.labelDensity t x l * (2*C * (w j.val u/meshWidth 0 N)) := by ring
    _ ≤ F.a.labelDensity t x l * (a*D/√c * (w j.val u/meshWidth 0 N)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (unpaid_coefficient ha hD hC hc.1 hsmall) hw) hq
    _ = a * F.a.labelDensity t x l * (D/√c * (w j.val u/meshWidth 0 N)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h₁.1.trans h₁.2) (mul_nonneg ha.le hq)).trans h₂

end Glass
