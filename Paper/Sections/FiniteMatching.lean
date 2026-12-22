import Paper.Sections.MatchLimit
import Paper.Sections.MatchedControl
import Paper.Sections.ReverseEstimates

open Filter Set Metric
open scoped Topology
namespace Glass

/-- At each finite resolution the forward piece must already be an
admissible Euler solution. Only the reverse piece may have residuals.
Times, budgets and test constants do not depend on the resolution. -/
def FiniteMatching : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ c C b₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < b₀ ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j * b^2 ≤ c →
    ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
    ∃ T H c₀ M : ℝ, ∃ D : Test → ℝ, 0 < T ∧ 0 < H ∧ T ≤ C*j ∧ H ≤ C ∧
      ∀ n : ℕ, ∃ k : ℕ, n < k ∧ ∃ F R : Path,
        MatchStep γ 1 T H (C*b) (C*j*b^3) (reference γ) f F R ∧
        TrialEstimate γ H M (trialError c₀ b n k) D R

theorem matched_from_finite (hf : FiniteMatching) : MatchedControl := by
  intro γ hg
  obtain ⟨c,C,b₀,hc,hC,hb₀,hs⟩ := hf γ hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr,hm⟩ := compact_paths hg hp
  obtain ⟨s,hs',hphys⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  refine ⟨c,C,min b₀ (min r s / C),hc,hC,by positivity,?_⟩
  intro b hb hsmall j hj hc' f h
  obtain ⟨hb',hb''⟩ := le_min_iff.mp hsmall
  obtain ⟨hr',hs''⟩ := le_min_iff.mp ((le_div_iff₀' hC).mp hb'')
  have hcb := mul_pos hC hb
  have hpk := (closedBall_subset_closedBall (x := reference γ) hs'').trans hphys
  obtain ⟨T,H,c₀,M,D,ht,hh,ht',hh',hsteps⟩ := hs b hb hb' j hj hc' f h
  refine ⟨T,H,ht,hh,ht',hh',?_⟩
  choose k hk F R hmatch he using hsteps
  let a := fun j => trialError c₀ b j (k j)
  have ha : Tendsto a atTop (𝓝 0) :=
    trial_error_zero c₀ b (N := id) strictMono_id (fun n => (hk n).le)
  have hA (t : ℝ) : Tendsto (fun j => t*a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul t
  have hw (i : Fin 3) (φ : Test) (hi : IsTest 1 H φ) :
      Tendsto (fun n => weak 1 H (R n) (fun u => u i) (fun u => -(flux γ u i)) φ)
        atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => D φ * a n)
    · intro n
      exact (he n).2.2.1 i φ hi
    · exact hA _
  have hE (φ : Test) (hi : IsTest 1 H φ) (hn : ∀ z, 0 ≤ φ z) :
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, e n ≤ weak 1 H (R n) (entropy γ) (fun _ => 0) φ := by
    exact ⟨fun n => -(D φ * a n),by simpa using (hA (D φ)).neg,
      fun n => (he n).2.2.2 φ hi hn⟩
  obtain ⟨W,σ,hσ,hw',_,had,hconv⟩ :=
    entropy_trial_limit hg one_pos hh hcb hpk (V := R)
      (fun n => (hmatch n).2.2.2.2.1.2)
      (hA M) (fun n => (he n).2.1) (fun n => (he n).1) hw hE
  exact matched_of_limit hg one_pos ht hh hcb (hm _ _ one_pos hcb hr').1
    (F ∘ σ) (R ∘ σ) (fun n => hmatch (σ n)) W had hw'.1 hconv

theorem all_from_finite (hf : FiniteMatching) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_matched (matched_from_finite hf)

end Glass
