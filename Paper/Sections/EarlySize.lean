import Paper.Sections.SingleCost
import Paper.Sections.EntryMassControl
import Paper.Sections.MeshLoss
import Paper.Sections.Seeded

/-! §9.1. At a fixed number of generations each target leaf has
vanishing size uniformly in time, in the trial and in the mesh.
The estimate does not use the quadratic bound on total splitting costs. -/
open Set Real
namespace Glass

theorem early_leaf_size {γ H : ℝ} {H₀ φ : ℝ → ℝ}
    (hg : 1 < γ) (hH : 0 ≤ H) (hp : IsCutProfile H₀) (hφ : IsLeafKernel φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
    ∃ K : ℝ, 0 < K ∧
    ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {L N : ℕ}
      {J : Finset (Fin L)} {tag : CellTag (Fin L) N n} {F : MeshRun (Fin L) κ ν N n H}
      {W : Weights N c b} {z : Slot J (n+1) (Fin (10*N))}
      {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
      {y : ν → ℝ} {O : Finset κ} {w : ℕ → Fin (10*N) → ℝ},
      0 < N → F.Valid γ (reference γ) c b → AllPass γ J tag W F r i y O φ →
      F.Seeded J z tag → F.update J c b = z → RealCosts F H₀ φ i w →
      ∀ j u, ∀ t ∈ Icc 0 H, F.a.m (tag j u) t ≤ K * √(meshWidth 0 N) := by
  obtain ⟨δ,hδ,hm⟩ := entry_mass_control hg hH
  obtain ⟨C,hC,hcost⟩ := bandCost_single hp hφ
  refine ⟨min δ (1/22),by positivity,?_⟩
  intro b hb c hc n
  obtain ⟨hδ',hb'⟩ := le_min_iff.mp hb.2
  have hb₀ := hb.1
  have hc₀ := hc.1
  have hM (k : ℕ) : 0 < generationMass c b k := by unfold generationMass; positivity
  have hMn := hM n
  refine ⟨2 * max 1 C / generationMass c b n,by positivity,?_⟩
  intro κ ν _ _ L N J tag F W z r i y O w hN hv ha hi hz hw j u t ht
  have h0 := left_mem_Icc.mpr hH
  have hm' (l) (s) (hs : s ∈ Icc 0 H) :=
    hm b ⟨hb₀,hδ'⟩ c hc hv l 0 s h0 hs hs.1
  have ht' : F.a.total H ≤ 1 := by
    have hinit := (hv.init.bounds ⟨hb₀.le,by linarith only [hb']⟩ hc.2).2
    norm_num at hinit
    unfold bandsMass at hinit
    calc
      _ ≤ ∑ l, 2 * F.a.m l 0 := by
        refine Finset.sum_le_sum fun l _ => ?_
        obtain ⟨s,hs,he,_⟩ := runningMass_attains (F.a.cont l) (right_mem_Icc.mpr hH)
        exact he.trans_le (hm' l s hs)
      _ = 2 * F.a.total 0 := by simp [TrialBand.total,runningMass,Finset.mul_sum]
      _ ≤ 1 := by linarith only [hinit,hb',F.d.nonneg_total h0,F.k.nonneg_total h0]
  have hW : F.W j u ≤ max 1 C * √(meshWidth 0 N) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [ha.base]
      exact (W.property.1 u).2.trans
        (le_mul_of_one_le_left (sqrt_nonneg _) (le_max_left _ _))
    · rw [← hw.1 k.succ,Fin.val_succ]
      let v : Fin (n+1) := k.castSucc
      have hv' : w (k.val+1) u = _ := hw.2 u v
      rw [hv']
      exact (hcost F.a _ hH (mesh_width_pos 0 hN) ht').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))
  have hmin : generationMass c b n ≤ generationMass c b j.val := by
    unfold generationMass
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (sqrt_nonneg _)
    exact div_le_div_of_nonneg_left hb₀.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ j.isLt))
  refine (hm' (tag j u) t ht).trans ?_
  rw [hi.realized hz j u]
  calc
    _ ≤ 2 * (F.W j u / generationMass c b j.val) :=
      mul_le_mul_of_nonneg_left (scaledTarget_le (hM _) (hv.positive j) u) (by norm_num)
    _ ≤ 2 * (max 1 C * √(meshWidth 0 N) / generationMass c b n) :=
      mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_left (hv.positive j u) hMn hmin).trans
          (div_le_div_of_nonneg_right hW hMn.le)) (by norm_num)
    _ = _ := by ring

end Glass
