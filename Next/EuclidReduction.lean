import Next.EuclidMatch
import Next.ForwardReduction

open Set Real Metric
namespace Glass

def EuclidConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∀ R H : ℝ, 0 < R → 0 < H →
  ∃ C D c₁ : ℝ, R ≤ C ∧ H ≤ C ∧ 0 ≤ D ∧ 0 < c₁ ∧
    ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j*b^2 ≤ c →
        ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
          ∃ T : ℝ, 0 < T ∧ T ≤ C*j ∧
          ∃ G : ∀ n : ℕ, ForwardGrid (n+1) c b,
            (∀ n, (G n).Estimates γ C D j) ∧
            ∀ a : ∀ n, (G n).Input, (∀ n, (G n).EuclidReady R (a n)) →
            ∃ F : ℕ → Path, ForwardApprox γ T f F ∧
              ∀ n, (G n).Output γ T C j (a n) (F n)

theorem matched_from_euclid (hf : EuclidConstruction) : MatchedControl := by
  intro γ hg
  obtain ⟨R,H,c₁,hR,hH,h₁,hr⟩ := LeafTable.reverse_target γ hg
  obtain ⟨C,D,c₂,hRC,hHC,hD,h₂,hfwd⟩ := hf γ hg R H hR hH
  have hC := hR.trans_le hRC
  let B := max C (‖acousticPair‖*C)
  have hB : 0 < B := hC.trans_le (le_max_left _ _)
  obtain ⟨c,hc,hc₀,hc',hsmall,hcut⟩ := joint_small hg hB hD (lt_min h₁ h₂)
  have hs₀ := (mul_le_mul_of_nonneg_right (show ‖acousticPair‖*C ≤ B from le_max_right _ _)
    (pow_nonneg hc.le 3)).trans hsmall
  have ht₀ : C*(3+D)*√c < shockCoeff γ/4 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C _) (by positivity)) (by positivity)) hcut
  obtain ⟨b₁,hb₁,hr'⟩ := hr c hc (le_min_iff.mp hc₀).1
  obtain ⟨b₂,hb₂,hf'⟩ := hfwd c hc (le_min_iff.mp hc₀).2
  obtain ⟨ρ,hρ,hmatch⟩ := ForwardGrid.euclid_match hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨s,hs,hphys⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  refine ⟨c,C,min (min b₁ b₂) (min c (min (ρ/R) (s/C))),hc,hC,by positivity,?_⟩
  intro b hb hb' j hj hjb f h
  simp only [le_min_iff] at hb'
  obtain ⟨⟨h₁',h₂'⟩,hbc,hρ',hs'⟩ := hb'
  have hpk := (closedBall_subset_closedBall (x := reference γ)
    ((le_div_iff₀' hC).mp hs')).trans hphys
  obtain ⟨T,hT,ht,G,hG,hprop⟩ := hf' b hb h₂' j hj hjb f h
  obtain ⟨m,_,d,hd,hl⟩ := hr' b hb h₁'
  refine ⟨T,H,hT,hH,ht,hHC,?_⟩
  have select (n : ℕ) : ∃ (l : ℕ) (hl : m (n+1) ≤ l) (U : Path) (a : (G n).Input),
      FixedTrial (d (n+1) l hl) U ∧ (G n).EuclidReady R a ∧
      ∀ F : Path, (G n).Output γ T C j a F →
        TrialPair γ T H (C*b) (C*j*b^3) (reference γ) F U := by
    obtain ⟨k₀,hk⟩ := (hG n).euclid_mesh hc hb hs₀
    let k := max k₀ (m (n+1))
    obtain ⟨hk',hw⟩ := hk k (le_max_left _ _)
    have hl' : m (n+1) ≤ (n+1+1)*k :=
      (le_max_right k₀ _).trans (Nat.le_mul_of_pos_left k (by omega))
    have hrev := hd (n+1) _ hl'
    obtain ⟨a,w,y,ha,_,hy,q,v,hend⟩ :=
      hmatch (hG n) (Nat.succ_pos n) hk' hj hb hbc hc' hR.le hRC hD ht₀
        hH.le ((le_div_iff₀' hR).mp hρ') hrev hw
    refine ⟨_,hl',_,a,⟨w,y,hy,rfl⟩,ha,?_⟩
    rintro F ⟨hF,hE,q',v',hF'⟩
    obtain ⟨h0,hB,hD',_⟩ := hrev.2.2.2.2.2 w y hy
    exact pair_of_shift hg hb hR hRC hj F _ hF hE h0 hB hD' hend hF'
  choose k hk U a hu using select
  obtain ⟨F,hF,ho⟩ := hprop a (fun n => (hu n).2.1)
  exact match_trials_subseq (R := U) hg hT hH (mul_pos hC hb) hpk h.1 hF
    (fun n => (hu n).2.2 _ (ho n)) (hl Nat.succ (fun _ _ h => Nat.succ_lt_succ h) k hk U (fun n => (hu n).1))

theorem all_from_euclid (hf : EuclidConstruction) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_matched (matched_from_euclid hf)

end Glass
