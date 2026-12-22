import Paper.Sections.TrialRun
import Paper.Sections.BracketCost
import Paper.Sections.Motion
import Paper.Sections.Stop

/-! §9.2. The a-k bracket is bounded away from zero after dividing out
the two densities, uniformly in all label sets and generations. -/
open Set
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

theorem run_bracket {γ H : ℝ} (hg : 1 < γ) (hH : 0 ≤ H) :
    ∃ ε a₀ : ℝ, 0 < ε ∧ 0 < a₀ ∧ ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) 1,
    ∀ {ι κ ν α : Type} [Fintype ι] [Fintype κ] [Fintype ν]
      {n : ℕ} {F : TrialRun ι κ ν α n H}, F.Valid γ (reference γ) c b →
      ∀ t ∈ Icc 0 H, ∀ x l r, F.v t (la l) ∈ Icc (1/2:ℝ) 3 →
        a₀ * F.a.labelDensity t x l * F.k.labelDensity t x r ≤
          ‖mixB (stateMatrix γ (F.U t x) 0 0) (fun i => bandsQ F.a F.d F.k t i x)
            (F.v t) (F.R t) (la l) (lk r)‖ := by
  have hp : reference γ 1 = 0 := rfl
  have hh : 0 < stateMatrix γ (reference γ) 0 0 := Real.exp_pos _
  obtain ⟨η,_,_,hη,_,_,hr⟩ := refined hg hp hH
  obtain ⟨ρ,hρ,hu⟩ := uniform_columns hg hp hH
  obtain ⟨δ,a₀,_,hδ,ha₀,_,hc⟩ := bracket_cost hg hh
  refine ⟨min (min (η/11) (ρ/11)) (min (δ/22) 1),a₀,by positivity,ha₀,?_⟩
  intro b hb c hcb ι κ ν α _ _ _ n F hf t ht x l r hv
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb.2
  obtain ⟨hbη,hbρ⟩ := le_min_iff.mp h₁
  obtain ⟨hbδ,hb₁⟩ := le_min_iff.mp h₂
  have hV : 0 < 11*b := mul_pos (by norm_num) hb.1
  have h₀ := (hf.init.bounds ⟨hb.1.le,hb₁⟩ hcb.2).2
  norm_num at h₀
  obtain ⟨data,_⟩ := MeasurableRows.data _ _ _ hf.rows hf.ba hf.bd hf.bk
  have hmax := (hr (11*b) ⟨hV.le,by linarith only [hbη]⟩ hf.motion data hf.eq h₀).1
  have hEnd := right_mem_Icc.mpr hH
  have hsys := hf.motion.preliminary hEnd hV hmax
  have hx := (hu (11*b) ⟨hV.le,by linarith only [hbρ]⟩ hEnd hsys t ht).2 x
  have hmt := (bandsMass_mono F.a F.d F.k ht hEnd ht.2).trans hmax
  have hm := (hf.motion.fields ht hmt).1 l
  have hs : |F.m t (la l)| ≤ δ := by
    rw [abs_of_nonneg hm.1]
    exact hm.2.trans (by linarith only [hbδ])
  obtain ⟨hk,hv₀⟩ := hf.motion.fixed t ht r
  have hv' : F.v t (la l) - F.v t (lk r) ∈ Icc (1/2:ℝ) 3 := by
    rwa [hv₀,sub_zero]
  have hbound := ((hc _ 0 _ hs (by simpa using hδ.le) hx
    (fun i => bandsQ F.a F.d F.k t i x) (F.v t) (F.R t) (la l) (lk r) hv'
    (F.a.density_pos ht x l) (F.k.density_pos ht x r)).2.1
    (hf.motion.left t ht l).2 hk).1.1
  exact hbound.trans ((neg_le_abs _).trans (gasMatrix_entry_le _ 0 1))

end Glass
