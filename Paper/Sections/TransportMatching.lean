import Paper.Sections.TransportEstimate
import Paper.Sections.ApproxMatching

/-! A sufficient condition for both main results using the transport
integral and the actual matrix compatibility error. -/
open Set Metric Filter
open scoped Topology
namespace Glass

/-- H,J and the coefficient of the mass budget are fixed before b.
No admissibility, exact conservation or time modulus at a finite scale
is required of the reverse path beyond the recorded trial data. -/
def TransportMatching : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ c C b₀ H J K : ℝ,
    0 < c ∧ 0 < C ∧ 0 < b₀ ∧ 0 < H ∧ H ≤ C ∧ 0 < K ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j * b^2 ≤ c →
    ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
    ∃ T : ℝ, 0 < T ∧ T ≤ C*j ∧
    ∃ F R : ℕ → Path, ForwardApprox γ T f F ∧
      (∀ n, TrialPair γ T H (C*b) (C*j*b^3) (reference γ) (F n) (R n)) ∧
      ∃ V ∈ Icc 0 (K*b), ∃ A₀ : ℝ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
        ∀ n, 0 ≤ η n ∧ TransportTrial γ H V J A₀ (η n) (reference γ) (R n)

theorem approximate_of_transport (hf : TransportMatching) : ApproxMatching := by
  intro γ hg
  obtain ⟨c,C,b₀,H,J,K,hc,hC,hb₀,hh,hH,hK,hs⟩ := hf γ hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨s,hs',hphys⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  obtain ⟨δ,hδ,h⟩ := trial_estimate_of_transport hg hh.le hp J
  refine ⟨c,C,min b₀ (min (s / C) (δ / K)),hc,hC,by positivity,?_⟩
  intro b hb hsmall j hj hc' f hnear
  obtain ⟨hb',hb''⟩ := le_min_iff.mp hsmall
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb''
  have hpk := (closedBall_subset_closedBall (x := reference γ)
    ((le_div_iff₀' hC).mp h₁)).trans hphys
  obtain ⟨T,ht,ht',F,R,ha,hp',V,hv,A₀,η,hη,he⟩ := hs b hb hb' j hj hc' f hnear
  obtain ⟨M,G,hG⟩ := h V ⟨hv.1,hv.2.trans ((le_div_iff₀' hK).mp h₂)⟩ A₀
  exact ⟨T,H,ht,hh,ht',hH,F,R,ha,hp',M,G,η,hη,fun n =>
    hG (mul_pos hC hb) hpk (hp' n).2.2.1 (he n).1 (he n).2⟩

theorem all_from_transport (hf : TransportMatching) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_approx (approximate_of_transport hf)

end Glass
