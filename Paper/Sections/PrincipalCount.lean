import Paper.Sections.AllPass

/-! §9.1. Count distinct designated principal d labels. Several
mesh cells may be assigned to the same label, including at level zero. -/
open Set (Ioc left_mem_Icc)
open Finset (sum_const sum_le_sum sum_le_sum_of_subset_of_nonneg mem_image)
open scoped Classical
namespace Glass
variable {γ H c b : ℝ} {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {N n : ℕ} {J : Finset ι} {tag : CellTag ι N n}
    {W : Weights N c b} {F : MeshRun ι κ ν N n H}
    {r : Fin (10*N) → ν} {i : Fin (n+1) → Fin (10*N) → κ}
    {y : ν → ℝ} {O : Finset κ} {φ : ℝ → ℝ}

theorem AllPass.principal_count (ha : AllPass γ J tag W F r i y O φ)
    (hv : F.Valid γ (reference γ) c b) (hH : 0 ≤ H) (hb : b ∈ Ioc (0:ℝ) 1)
    (hc : c ≤ 1) :
    ((Finset.univ.image (Function.uncurry i)).card : ℝ) ≤ 11 * (4:ℝ)^n := by
  let S := Finset.univ.image (Function.uncurry i)
  have ht := left_mem_Icc.mpr hH
  have hinit := (hv.init.bounds ⟨hb.1.le,hb.2⟩ hc).2
  norm_num at hinit
  unfold bandsMass at hinit
  have hpos := hb.1
  apply le_of_mul_le_mul_right _ (show 0 < b/(4:ℝ)^n by positivity)
  calc
    _ = ∑ _k ∈ S, b/(4:ℝ)^n := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, F.d.m k 0 := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨⟨j,u⟩,_,rfl⟩ := mem_image.mp hk
      change b/(4:ℝ)^n ≤ F.d.m (i j u) 0
      rw [ha.mass]
      exact div_le_div_of_nonneg_left hpos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ j.isLt))
    _ ≤ ∑ k, F.d.m k 0 := sum_le_sum_of_subset_of_nonneg S.subset_univ
      (fun k _ _ => F.d.pos k 0 ht)
    _ = F.d.total 0 := by simp [TrialBand.total,runningMass]
    _ ≤ 11*b := by linarith only [hinit,F.a.nonneg_total ht,F.k.nonneg_total ht]
    _ = _ := by field_simp

end Glass
