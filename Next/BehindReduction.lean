import Next.Behind
import Next.ForwardReduction

open Real Set MeasureTheory
namespace Glass

theorem inv_chi_le {γ : ℝ} (hg : 1 < γ) {b : ℝ} (hb : 0 < b) : 1 / chi γ b ≤ 1 := by
  have h : 1 ≤ chi γ b ^ 2 := by
    rw [chi_sq hg]
    linarith only [mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr hb.le)
      (show 0 ≤ 1-alpha γ by linarith [(alpha_bounds hg).2])]
  apply (div_le_iff₀ (chi_pos hg b)).mpr
  nlinarith only [h,chi_pos hg b]

/-- Real forward paths are still required. The terminal contact property
is deduced below from their post-shock representation. -/
def BehindConstruction : Prop :=
  ∀ γ : ℝ, ∀ hg : 1 < γ, ∀ R H : ℝ, 0 < R → 0 < H →
  ∃ C D c₁ : ℝ, R ≤ C ∧ H ≤ C ∧ 0 ≤ D ∧ 0 < c₁ ∧
    ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j*b^2 ≤ c →
        ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
          ∃ T : ℝ, 8 ≤ T ∧ T ≤ C*j ∧
          ∃ G : ∀ n : ℕ, ForwardGrid (n+1) c b,
            (∀ n, (G n).Estimates γ C D j) ∧
            ∀ a : ∀ n, (G n).Input, (∀ n, (G n).Ready R (a n)) →
            ∃ F : ℕ → Path, ForwardApprox γ T f F ∧
              ∀ n, Budget 1 T (reference γ) (C*b) (F n) ∧
                EntropyBudget γ 1 T (reference γ) (C*j*b^3) (F n) ∧
                ∃ (r : ℝ) (q v : Tilt.Plane → ℝ), 0 < r ∧ r < 1/chi γ b ∧
                  ForwardGrid.Behind hg (a n) q v (1/chi γ b) r ∧
                  ∀ u ∈ Icc (4+1/chi γ b) (8:ℝ),
                    SliceEq 1 (F n (T-8+u)) ((a n).behind γ q v u)

theorem forward_from_behind (hf : BehindConstruction) : ForwardConstruction := by
  intro γ hg R H hR hH
  obtain ⟨C,D,c₁,hC,hCH,hD,h₁,h⟩ := hf γ hg R H hR hH
  refine ⟨C,D,c₁,hC,hCH,hD,h₁,?_⟩
  intro c hc hc'
  obtain ⟨b₀,h₀,hb⟩ := h c hc hc'
  refine ⟨b₀,h₀,?_⟩
  intro b hb' hb₀ j hj hjb f hnear
  obtain ⟨T,hT,ht,G,hG,ha⟩ := hb b hb' hb₀ j hj hjb f hnear
  refine ⟨T,by linarith only [hT],ht,G,hG,?_⟩
  intro a hready
  obtain ⟨F,hF,hs⟩ := ha a hready
  refine ⟨F,hF,fun n => ?_⟩
  obtain ⟨hu,he,r,q,v,hr,hrd,hbck,hend⟩ := hs n
  have hd := inv_chi_le hg hb'
  have hh := hend 8 ⟨by linarith only [hd],le_rfl⟩
  rw [sub_add_cancel] at hh
  obtain ⟨Q,V,hmatch⟩ := hbck.terminal_slice (hready n) hr hrd hd
  exact ⟨hu,he,Q,V,hh.trans hmatch⟩

theorem all_from_behind (hf : BehindConstruction) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_forward (forward_from_behind hf)

end Glass
