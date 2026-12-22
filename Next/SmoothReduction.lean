import Next.EuclidReduction
import Next.Propagation

open Set Real
namespace Glass

def SmoothConstruction : Prop :=
  ∀ γ : ℝ, ∀ hg : 1 < γ, ∀ R H : ℝ, 0 < R → 0 < H →
  ∃ C D : ℝ, R ≤ C ∧ H ≤ C ∧ 0 ≤ D ∧ ∀ δ : ℝ, 0 < δ → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j*b^2 ≤ c →
        ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
          ∃ T : ℝ, 8 ≤ T ∧ T ≤ C*j ∧
          ∃ G : ∀ n : ℕ, ForwardGrid (n+1) c b,
            (∀ n, (G n).Estimates γ C D j) ∧
            ∀ a : ∀ n, (G n).Input, (∀ n, (G n).EuclidReady R (a n)) →
            ∃ F : ℕ → Path, ForwardApprox γ T f F ∧
              ∀ n, Budget 1 T (reference γ) (C*b) (F n) ∧
                EntropyBudget γ 1 T (reference γ) (C*j*b^3) (F n) ∧
                ‖(G n).u (a n).x 0‖ + C*c^5*b^7 ≤ δ*b ∧
                2*(R*b^6) + |(G n).out (a n).x 0 -
                  (entropy γ (reference γ) + jump γ b)| ≤ δ*b ∧
                ∃ q v : Tilt.Plane → ℝ,
                  (∀ x, (q (4+1/chi γ b*(1-x),x),v (4+1/chi γ b*(1-x),x)) =
                    outgoingPair hg ((a n).param x)) ∧
                  (∀ p ∈ Tilt.strip 1 1 4 12 (1/chi γ b) ((1-b/64)/chi γ b),
                    Tilt.SmoothAt γ q v (fun x => (a n).S x-(a n).z) p) ∧
                  ∀ u ∈ Icc (4+1/chi γ b) (8:ℝ),
                    SliceEq 1 (F n (T-8+u)) ((a n).behind γ q v u)

theorem euclid_from_smooth (hf : SmoothConstruction) : EuclidConstruction := by
  intro γ hg R H hR hH
  obtain ⟨C,D,hC,hCH,hD,h⟩ := hf γ hg R H hR hH
  obtain ⟨δ,η,hδ,hη,hprop⟩ := ForwardGrid.propagation_from_data hg (hR.le.trans hC) hR.le
  obtain ⟨c₁,h₁,htrial⟩ := h δ hδ
  have hβ := beta_pos hg
  refine ⟨C,D,min c₁ (min 1 (beta γ/320)),hC,hCH,hD,by positivity,?_⟩
  intro c hc hc'
  simp only [le_min_iff] at hc'
  obtain ⟨b₀,h₀,hb⟩ := htrial c hc hc'.1
  refine ⟨min b₀ η,lt_min h₀ hη,?_⟩
  intro b hb' hb₀ j hj hjb f hnear
  obtain ⟨hb₀',hbη⟩ := le_min_iff.mp hb₀
  obtain ⟨T,hT,ht,G,hG,ha⟩ := hb b hb' hb₀' j hj hjb f hnear
  refine ⟨T,by linarith only [hT],ht,G,hG,?_⟩
  intro a hready
  obtain ⟨F,hF,hs⟩ := ha a hready
  refine ⟨F,hF,fun n => ?_⟩
  obtain ⟨hu,he,hq,hs₀,q,v,hline,hsol,hend⟩ := hs n
  have hd := inv_chi_le hg hb'
  have hh := hend 8 ⟨by linarith only [hd],le_rfl⟩
  rw [sub_add_cancel] at hh
  obtain ⟨Q,V,hmatch⟩ := (hprop (hready n).1 (hG n) (Nat.succ_pos n) hc hc'.2.1
    (by linarith only [hc'.2.2]) hb' hbη hq hs₀ hline hsol).2.1
  exact ⟨hu,he,Q,V,hh.trans hmatch⟩

theorem all_from_smooth (hf : SmoothConstruction) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_euclid (euclid_from_smooth hf)

end Glass
