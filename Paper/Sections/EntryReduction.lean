import Paper.Sections.EarlySquareBound

/-! §9.1. One mesh threshold for all the indices up through n. -/
noncomputable section
open Set Real Filter
open scoped Classical Topology
namespace Glass

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

theorem entry_reduction (hg : 1 < γ) (hH : 0 ≤ H)
    (hp : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
    ∀ᶠ N : ℕ in atTop,
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ}
      {S : Finset κ} [Nonempty (↥S)],
      F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → RealCosts F H₀ φ i w →
      SharedSpeed F.a H₀ (meshWidth 0 N) → PrincipalTable F i S →
      (∀ t ∈ Icc 0 H, ∀ a b : S, F.d.X a 0 ≤ F.d.X b 0 →
        (F.d.X b 0 - F.d.X a 0)/2 ≤ F.d.X b t - F.d.X a t) →
      ∀ j : Fin (n+1), √(entrySquare (fun v : S => F.d.X v) F.a H₀ (meshWidth 0 N) j.val)
        ≤ (∑ l ∈ J, waveLeaf F H₀ S j l) + 5 * generationMass c b j.val := by
  obtain ⟨ε,hε,hearly⟩ := early_leaf_size hg hH hp hφ
  obtain ⟨δ,hδ,hlate⟩ := late_targets hg hH
  obtain ⟨η,hη,hm⟩ := entry_mass_control hg hH
  refine ⟨min 1 (min ε (min δ η)),by positivity,?_⟩
  intro b hb c hc n
  obtain ⟨hb₁,hb'⟩ := le_min_iff.mp hb.2
  obtain ⟨hbε,hb''⟩ := le_min_iff.mp hb'
  obtain ⟨hbδ,hbη⟩ := le_min_iff.mp hb''
  obtain ⟨K,hK,hsize⟩ := hearly b ⟨hb.1,hbε⟩ c hc n
  let C := 11*4^n*K*(6*generationMass c b 0)
  have hw : Tendsto (fun N : ℕ => meshWidth 0 N) atTop (𝓝 0) := by
    simpa [meshWidth] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 8))
  have hlim : Tendsto (fun N : ℕ => C*√(meshWidth 0 N)) atTop (𝓝 0) := by
    simpa using hw.sqrt.const_mul C
  have hb₀ := hb.1
  have hc₀ := hc.1
  have hM : 0 < generationMass c b n := by unfold generationMass; positivity
  filter_upwards [eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (pow_pos hM 2))] with N hN hsmall
  intro κ ν _ _ L J tag F W z r i y O w S _ hv ha hi hz hcost hs ht hsep j
  have he := wave_entry_system (j := j.val) (K := fun k : S => F.d.A k)
    (D := fun k : S => F.d.X k) hH hp ha.mesh.small.1 (fun k => F.d.lip k)
    (fun k => (ha.mesh.right k).1) F.a.lip hv.vel
  have hx := ha.early_square_bound hv hi hz ht hp hs ⟨hb.1,hb₁⟩ hc.2 hsep j he
    (hm b ⟨hb.1,hbη⟩ c hc hv) hK.le (hsize hN hv ha hi hz hcost)
  have hmin : generationMass c b n ≤ generationMass c b j.val := by
    unfold generationMass
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (sqrt_nonneg _)
    exact div_le_div_of_nonneg_left hb₀.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ j.isLt))
  have hx' := (sqrt_le_iff.mpr ⟨hM.le,hx.trans (le_of_lt hsmall)⟩).trans hmin
  have ht' := hlate b ⟨hb.1,hbδ⟩ c hc (S := S) hv ha hi hz hp j
  exact (hi.entry_split j he).trans ((add_le_add (add_le_add le_rfl ht') hx').trans_eq
    (by ring))

end Glass
