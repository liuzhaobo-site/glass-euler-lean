import Paper.Sections.SortedData
import Paper.Sections.GridStrongTrial
import Paper.Sections.ReverseStrong

/-! Lemma 6.1 from sorted continuous trials. The precision threshold
may depend on n. All constants are fixed before taking this limit. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Classical
namespace Glass.LeafTable

variable {γ H : ℝ} {H₀ φ : ℝ → ℝ}

def AtResolution (γ H c b : ℝ) (H₀ φ : ℝ → ℝ) (n N : ℕ) : Prop :=
  ∃ (κ : Type) (_i : Fintype κ) (F : SortedFamily H c b N n κ), Branches γ H₀ φ F

theorem sorted_family (hg : 1 < γ) (hH : 512 ≤ H) (hc : IsCutProfile H₀)
    (hφ : IsLeafKernel φ) :
    ∃ ε c₁ C : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < C ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁,
      (∀ n : ℕ, ∀ᶠ N : ℕ in atTop, AtResolution γ H c b H₀ φ n N) →
      ReverseFamily γ c b C H := by
  have hh : 0 < H := by linarith
  obtain ⟨α,c₁,C,hα,hc₁,hC,hd⟩ := branch_data (φ := φ) hg hH hc
  obtain ⟨β,c₂,K,D,G,hβ,hc₂,_,_,hs⟩ := grid_strong_trial_of_motion hg hH hc hφ
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨s,hs',hphys⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  obtain ⟨r,hr,ht⟩ := trial_estimate_of_strong hg hh.le hp D
  refine ⟨min (min α β) (min (s/C) (r/11)),min c₁ c₂,C,by positivity,
    lt_min hc₁ hc₂,hC,?_⟩
  intro b hb c h hF
  obtain ⟨hab,hbr⟩ := le_min_iff.mp hb.2
  obtain ⟨ha,hβ'⟩ := le_min_iff.mp hab
  obtain ⟨hp',hr'⟩ := le_min_iff.mp hbr
  obtain ⟨hc₁',hc₂'⟩ := le_min_iff.mp h.2
  have hpk := (closedBall_subset_closedBall (x := reference γ)
    ((le_div_iff₀' hC).mp hp')).trans hphys
  have hb₀ := hb.1
  obtain ⟨M,Q,hQ⟩ := ht (11*b) ⟨by positivity,
    (le_div_iff₀' (by norm_num : (0:ℝ)<11)).mp hr'⟩ K G
  have hall (n : ℕ) : ∃ k : ℕ, 0 < k ∧ n ≤ k ∧
      ∀ N ≥ k, ∃ d : ReverseData N c b, ReverseConditions γ C H d ∧
        ∀ U, FixedTrial d U → TrialEstimate γ H M (trialError c b n N) Q U := by
    obtain ⟨k,hk⟩ := eventually_atTop.1
      ((hF n).and (hs b ⟨hb₀,hβ'⟩ c ⟨h.1,hc₂'⟩ n))
    refine ⟨max (n+1) k,by omega,by omega,?_⟩
    intro N hN
    obtain ⟨⟨κ,i,F,hf⟩,he⟩ := hk N (by omega)
    obtain ⟨d,hcond,heq⟩ := hd b ⟨hb₀,ha⟩ c ⟨h.1,hc₁'⟩ (by omega : 0 < N) hf
    refine ⟨d,hcond,?_⟩
    intro U hu
    have htrial : StrongTrial γ H (11*b) D K (trialError c b n N) G (reference γ) U := by
      obtain ⟨σ,x,hfix,rfl⟩ := (heq U).mp hu
      exact he (hf.valid σ x) (hf.seed σ x) hfix (hf.grid σ x hfix)
    refine hQ _ (by unfold trialError; positivity) U htrial ?_
    have hbgt : Budget 1 H (reference γ) (C*b) U := by
      obtain ⟨w,y,hy,rfl⟩ := hu
      exact (hcond.2.2.2.2.2 w y hy).2.1
    exact bounded_state_integral htrial.1 (strip_ball (mul_pos hC hb₀) htrial.1 hbgt.2)
      (entropy_measurable γ) ((entropy_smooth hg).continuousOn.mono hpk)
  choose k hk hk' hd' using hall
  choose d hc' hd'' using hd'
  exact reverse_family_of_estimates hg hh (mul_pos hC hb₀) hpk k hk hk' d hc' M Q hd''

def SortedConstruction : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ H c₀ : ℝ, ∃ H₀ φ : ℝ → ℝ,
    512 ≤ H ∧ 0 < c₀ ∧ IsCutProfile H₀ ∧ IsLeafKernel φ ∧
    ∀ c ∈ Ioc (0:ℝ) c₀, ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Ioc (0:ℝ) b₀,
      ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, AtResolution γ H c b H₀ φ n N

theorem reverse_of_sorted (ha : SortedConstruction) : ReverseTarget := by
  intro γ hg
  obtain ⟨H,c₀,H₀,φ,hH,hc₀,hc,hφ,hr⟩ := ha γ hg
  obtain ⟨ε,c₁,C,hε,hc₁,hC,hs⟩ := sorted_family hg hH hc hφ
  refine ⟨C,H,min c₀ c₁,hC,by linarith,lt_min hc₀ hc₁,?_⟩
  intro c hp h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  obtain ⟨b₀,hb₀,hb⟩ := hr c ⟨hp,h₁⟩
  refine ⟨min b₀ ε,lt_min hb₀ hε,?_⟩
  intro b hp' h'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h'
  exact hs b ⟨hp',h₄⟩ c ⟨hp,h₂⟩ (hb b ⟨hp',h₃⟩)

end Glass.LeafTable

