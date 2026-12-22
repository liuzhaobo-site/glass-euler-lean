import Next.ForwardGrid
import Next.ForwardExtract
import Next.ContactPair
import Next.ReverseClosure
import Next.JointSmall

open Set Real Metric
namespace Glass

theorem matched_from_forward (hf : ForwardConstruction) : MatchedControl := by
  intro γ hg
  obtain ⟨R,H,c₁,hR,hH,h₁,hr⟩ := LeafTable.reverse_target γ hg
  obtain ⟨C,D,c₂,hRC,hHC,hD,h₂,hfwd⟩ := hf γ hg R H hR hH
  have hC := hR.trans_le hRC
  obtain ⟨c,hc,hc₀,hc',hsmall,hcut⟩ := joint_small hg hC hD (lt_min h₁ h₂)
  obtain ⟨b₁,hb₁,hr'⟩ := hr c hc (le_min_iff.mp hc₀).1
  obtain ⟨b₂,hb₂,hf'⟩ := hfwd c hc (le_min_iff.mp hc₀).2
  obtain ⟨ρ,hρ,hmatch⟩ := joint_reverse_match hg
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
      FixedTrial (d (n+1) l hl) U ∧ (G n).Ready R a ∧
      ∀ F : Path, (G n).Output γ T C j a F →
        TrialPair γ T H (C*b) (C*j*b^3) (reference γ) F U := by
    obtain ⟨hK,hv,hne,hu,ho,hm,hjump,he⟩ := hG n
    obtain ⟨k₀,hk⟩ := mesh_of_trace (E := ℝ × ℝ) (n+1) hc hb hsmall one_pos
    let k := max k₀ (m (n+1))
    obtain ⟨hk',_,_,hw⟩ := hk k (le_max_left _ _)
    have hl' : m (n+1) ≤ (n+1+1)*k :=
      (le_max_right k₀ _).trans (Nat.le_mul_of_pos_left k (by omega))
    have hrev := hd (n+1) _ hl'
    obtain ⟨x,w,y,hx,_,hy,q,v,S,hS,ha,hL,hU,hvar,hder,hend,_,z,hz⟩ :=
      hmatch hK hv hne (Nat.succ_pos n) hk' hj hb hbc hc' hR.le hRC hD hcut
        hH.le ((le_div_iff₀' hR).mp hρ') hrev (G n).u (G n).out (G n).move
        hu ho hm (fun x => hw _ (hjump x)) he
    refine ⟨_,hl',_,⟨x,S,z⟩,⟨w,y,hy,rfl⟩,⟨hx,hS,ha,hL,hU,hvar,hder,hz⟩,?_⟩
    rintro F ⟨hF,hE,q',v',hF'⟩
    obtain ⟨h0,hB,hD',_⟩ := hrev.2.2.2.2.2 w y hy
    exact pair_of_shift hg hb hR hRC hj F _ hF hE h0 hB hD' hend hF'
  choose k hk U a hu using select
  obtain ⟨F,hF,ho⟩ := hprop a (fun n => (hu n).2.1)
  exact match_trials_subseq (R := U) hg hT hH (mul_pos hC hb) hpk h.1 hF
    (fun n => (hu n).2.2 _ (ho n)) (hl Nat.succ (fun _ _ h => Nat.succ_lt_succ h) k hk U (fun n => (hu n).1))

theorem all_from_forward (hf : ForwardConstruction) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_matched (matched_from_forward hf)

end Glass
