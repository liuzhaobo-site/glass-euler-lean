import Next.StripSolution
import Next.SmoothReduction

open Set Real
namespace Glass

def ForwardAssembly : Prop :=
  ∀ γ : ℝ, ∀ hg : 1 < γ, ∀ R H : ℝ, 0 < R → 0 < H →
  ∃ C D : ℝ, R ≤ C ∧ H ≤ C ∧ 0 ≤ D ∧ ∀ δ : ℝ, 0 < δ → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j*b^2 ≤ c →
        ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
          ∃ T : ℝ, 8 ≤ T ∧ T ≤ C*j ∧
          ∃ G : ∀ n : ℕ, ForwardGrid (n+1) c b,
            (∀ n, (G n).Estimates γ C D j) ∧
            ∀ a : ∀ n, (G n).Input, (∀ n, (G n).EuclidReady R (a n)) →
            (∀ n, ‖(G n).u (a n).x 0‖ + C*c^5*b^7 ≤ δ*b ∧
                2*(R*b^6) + |(G n).out (a n).x 0 -
                  (entropy γ (reference γ) + jump γ b)| ≤ δ*b) ∧
            ∀ q v : ℕ → Tilt.Plane → ℝ,
              (∀ n, (∀ x, (q n (4+1/chi γ b*(1-x),x),v n (4+1/chi γ b*(1-x),x)) =
                    outgoingPair hg ((a n).param x)) ∧
                ∀ p ∈ Tilt.strip 1 1 4 12 (1/chi γ b) ((1-b/64)/chi γ b),
                  Tilt.SmoothAt γ (q n) (v n) (fun x => (a n).S x-(a n).z) p) →
            ∃ F : ℕ → Path, ForwardApprox γ T f F ∧
              ∀ n, Budget 1 T (reference γ) (C*b) (F n) ∧
                EntropyBudget γ 1 T (reference γ) (C*j*b^3) (F n) ∧
                ∀ u ∈ Icc (4+1/chi γ b) (8:ℝ),
                  SliceEq 1 (F n (T-8+u)) ((a n).behind γ (q n) (v n) u)

set_option maxHeartbeats 350000 in
theorem smooth_from_assembly (hl : TiltRestart) (hf : ForwardAssembly) : SmoothConstruction := by
  intro γ hg R H hR hH
  obtain ⟨C,D,hC,hCH,hD,h⟩ := hf γ hg R H hR hH
  obtain ⟨δ,η,hδ,hη,hex⟩ := ForwardGrid.strip_solution hl hg (hR.le.trans hC) hR.le
  refine ⟨C,D,hC,hCH,hD,?_⟩
  intro ε hε
  obtain ⟨c₁,h₁,htrial⟩ := h (min δ ε) (lt_min hδ hε)
  have hβ := beta_pos hg
  refine ⟨min c₁ (min 1 (beta γ/320)),by positivity,?_⟩
  intro c hc hc'
  simp only [le_min_iff] at hc'
  obtain ⟨b₀,h₀,hb⟩ := htrial c hc hc'.1
  refine ⟨min b₀ η,lt_min h₀ hη,?_⟩
  intro b hb' hb₀ j hj hjb f hnear
  obtain ⟨hb₀',hbη⟩ := le_min_iff.mp hb₀
  obtain ⟨T,hT,ht,G,hG,ha⟩ := hb b hb' hb₀' j hj hjb f hnear
  refine ⟨T,hT,ht,G,hG,?_⟩
  intro a hready
  obtain ⟨hsmall,hglue⟩ := ha a hready
  have hδ' := mul_le_mul_of_nonneg_right (min_le_left δ ε) hb'.le
  have hε' := mul_le_mul_of_nonneg_right (min_le_right δ ε) hb'.le
  have hsol (n : ℕ) := hex (G := G n) (a := a n)
    (hready n).1 (hG n) (Nat.succ_pos n) hc hc'.2.1 (by linarith only [hc'.2.2])
    hb' hbη ((hsmall n).1.trans hδ') ((hsmall n).2.trans hδ')
  choose q v hqv using hsol
  obtain ⟨F,hF,hend⟩ := hglue q v hqv
  refine ⟨F,hF,fun n => ?_⟩
  obtain ⟨h₁',h₂',h₃'⟩ := hend n
  exact ⟨h₁',h₂',(hsmall n).1.trans hε',(hsmall n).2.trans hε',q n,v n,
    (hqv n).1,(hqv n).2,h₃'⟩

theorem all_from_assembly (hl : TiltRestart) (hf : ForwardAssembly) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_smooth (smooth_from_assembly hl hf)

end Glass
