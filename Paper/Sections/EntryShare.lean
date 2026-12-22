import Paper.Sections.EntrySquare

/-! (9.3) reduced to the actual ℓ² entry sizes, including the cost
for the generation immediately following the final assigned one. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}

variable {L N n : ℕ} {κ ν : Type} [Fintype κ] [Fintype ν] {H₀ φ : ℝ → ℝ}

omit [Fintype κ] [Fintype ν] in
theorem RealCosts.nonneg {F : MeshRun (Fin L) κ ν N n H}
    {i : Fin (n+1) → Fin (10*N) → κ} {w : ℕ → Fin (10*N) → ℝ}
    (hw : RealCosts F H₀ φ i w) (hN : 0 < N) (hφ : IsLeafKernel φ)
    (h₀ : ∀ u, 0 ≤ F.W 0 u) : ∀ j ≤ n+1, ∀ u, 0 ≤ w j u := by
  rintro (_|j) hj u
  · have hz : w 0 = F.W 0 := hw.1 0
    rw [hz]
    exact h₀ u
  have he := hw.2 u ⟨j,hj⟩
  rw [show w (j+1) u = _ from he]
  refine mul_nonneg (mesh_width_pos 0 hN).le (Real.sSup_nonneg ?_)
  rintro _ ⟨t,ht,rfl⟩
  exact bandCost_nonneg F.a hφ _ _ (mem_chargeTimes_iff.mp ht).1

theorem entry_share (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) (A : ℝ) (hA : 0 < A) :
    ∃ ε G : ℝ, 0 < ε ∧ 0 < G ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N n : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → RealCosts F H₀ φ i w → SharedSpeed F.a H₀ (meshWidth 0 N) →
      PrincipalTable F i S →
      (∀ j : Fin (n+1), entrySquare (fun k : S => F.d.X k) F.a H₀ (meshWidth 0 N) j.val ≤
        A*(generationMass c b j.val)^2) → ShareBound G c b F w := by
  obtain ⟨ε,C,hε,hC,he⟩ := entry_square_cost hg hH hc hφ
  refine ⟨ε,C*A,hε,by positivity,?_⟩
  intro b hb c hc' κ ν _ _ L N n J tag F W z r i y O w S _ hN hv ha hi hw hs hp hB
  refine ⟨hw.1,hw.nonneg hN hφ (hv.positive 0),?_⟩
  intro j hj
  let l : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  rw [mul_assoc]
  exact (he b hb c hc' hN hv ha hi hw hs hp l).trans (mul_le_mul_of_nonneg_left (hB l) hC.le)

end Glass
