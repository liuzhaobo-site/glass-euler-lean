import Paper.Sections.AllPass

/-! (9.4) at every time strictly after a designated passage. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


theorem mesh_amount (hg : 1 < γ) (hp : p 1 = 0) (hH : 512 ≤ H) (G : ℝ) :
    ∃ ε D A : ℝ, 0 < ε ∧ 0 < D ∧ 0 < A ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
      {J : Finset ι} {tag : CellTag ι N n} {F : MeshRun ι κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ} {w : ℕ → Fin (10*N) → ℝ},
      0 < N → F.Valid γ p c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → ShareBound G c b F w →
      ∀ j : Fin (n+1), ∀ u, ∀ t ∈ Icc 0 H,
        F.d.X (i j u) t < meshCenter N u - meshWidth 0 N →
        ∀ x ∈ meshCell 0 N u.val,
        D / √c * (w j.val u / meshWidth 0 N) ≤
          A * (b/4^j.val)^3 * F.a.m (tag j u) 0 / meshWidth 0 N ∧
        A * (b/4^j.val)^3 * F.a.m (tag j u) 0 / meshWidth 0 N ≤
          F.k.labelDensity t x (r u) := by
  let h := stateMatrix γ p 0 0
  have hh : 0 < h := exp_pos _
  obtain ⟨η,C,hη,hC,he⟩ := cell_estimate hg hp hH
  refine ⟨min 1 (η/11),shareCoeff γ h C 1 G,amountCoeff γ h C 1,by positivity,
    shareCoeff_pos hg hh hC 1 G,amountCoeff_pos hg hh hC 1,?_⟩
  intro b hb c hc ι κ ν _ _ _ N n J tag F W z r i y O φ w hN hv ha hi hz hs j u t ht hpass x hx
  have hm := ha.mesh
  have hb' := hb.1
  obtain ⟨hb₁,hbη⟩ := le_min_iff.mp hb.2
  have h₀ := (hv.init.bounds ⟨hb.1.le,hb₁⟩ hc.2).2
  norm_num at h₀
  obtain ⟨hX,hcomp,_⟩ := F.fixed z hi.initial hz
  have hn := ((hm.plan hX).fixed hcomp).2
  let l := tag j u
  have hl : l ∉ J := (hi.covers l).mpr ⟨j,u,rfl⟩
  obtain ⟨hτ,_,hτ'⟩ := hm.target l hl
  obtain ⟨hcross,hbal⟩ := he (11*b) ⟨by positivity,by linarith⟩ hv.motion hv.rows hv.ba hv.bd hv.bk
    hv.eq h₀ (ha.active j u) (hn l hl) (hm.left l).1 (hm.right (i j u)).1 hm.small hτ hτ'
    ((hX l).trans (ha.site j u)) (ha.hit j u)
  have hu := hi.realized hz j u
  rw [← hs.realized j] at hu
  rw [ha.mass j u,hu] at hcross
  rw [TrialBand.labelDensity,(hm.stationary (r u)).2.1,(hm.stationary (r u)).2.2 t ht,
    ha.center u,hu]
  have hw := mesh_width_pos 0 hN
  exact generation_amount (n := n+1) hg hh hC hc.1 hb.1 w (fun a h => hs.nonneg a h.le)
    (hs.initial ha) (fun a h => hs.total a (by omega)) j.val j.isLt u hm.kernel
    (pow_pos hw 5) (pow_pos hw 5) hw (meshCenter_dist hN u hx)
    (hcross.passed ht hw hpass) (hbal.passed ht)

end Glass
