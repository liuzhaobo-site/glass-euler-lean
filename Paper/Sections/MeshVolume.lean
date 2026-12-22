import Paper.Sections.MeshLoss

/-! §9.2. The designated generation-zero principal wave is included
in the initial total V. It suffices to count it once, even if several
cells are assigned to the same wave. -/
open Set
namespace Glass

variable {γ H : ℝ}

theorem AllPass.volume {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {N n : ℕ} {c b : ℝ} {J : Finset ι} {tag : CellTag ι N n} {W : Weights N c b}
    {F : MeshRun ι κ ν N n H} {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
    {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ}
    (ha : AllPass γ J tag W F r i y O φ) (hN : 0 < N) (hH : 0 ≤ H) :
    b ≤ bandsMass F.a F.d F.k 0 := by
  let u : Fin (10*N) := ⟨0,by omega⟩
  have ht := left_mem_Icc.mpr hH
  have hm : F.d.m (i 0 u) 0 = b := by simpa using ha.mass 0 u
  have hd : b ≤ F.d.total 0 := by
    rw [show F.d.total 0 = ∑ s, F.d.m s 0 by simp [TrialBand.total,runningMass]]
    exact hm.symm.trans_le (Finset.single_le_sum (fun s _ => F.d.pos s 0 ht)
      (Finset.mem_univ (i 0 u)))
  unfold bandsMass
  linarith only [hd,F.a.nonneg_total ht,F.k.nonneg_total ht]

theorem mesh_loss_volume {H₀ : ℝ → ℝ} (hg : 1 < γ) (hH : 512 ≤ H) (hp : IsCutProfile H₀)
    (G : ℝ) (hG : 0 < G) :
    ∃ ε c₁ D : ℝ, 0 < ε ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < D ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ} {w : ℕ → Fin (10*N) → ℝ},
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → ShareBound G c b F w →
      RealCosts F H₀ φ i w → F.Observables γ → SharedSpeed F.a H₀ (meshWidth 0 N) →
      (∀ t ∈ Icc 0 H, (∀ l, F.v t (la l) ∈ Icc (1/2:ℝ) 3) ∧ ∀ i, F.v t (ld i) ≤ 0) →
      meshLoss γ F H₀ r ≤ D * bandsMass F.a F.d F.k 0 * (generationMass c b n)^2 := by
  obtain ⟨ε,c₁,D,hε,hc₁,hle,hD,hbound⟩ := mesh_loss hg hH hp G hG
  refine ⟨ε,c₁,D*11,hε,hc₁,hle,by positivity,?_⟩
  intro b hb c hc κ ν _ _ L N n J tag F W z r i y O φ w hN hv ha hi hz hs hw ho hspt hvel
  have he := hbound b hb c hc hN hv ha hi hz hs hw ho hspt hvel
  rw [← mul_assoc D 11 b] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ha.volume hN (by linarith)) (by positivity)) (sq_nonneg _))

end Glass
