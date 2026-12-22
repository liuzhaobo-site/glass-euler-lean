import Paper.Sections.RunErrors
import Paper.Sections.RunSystem

/-! §9.3. Compactness and the endpoint conclusions from the same trials. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {γ H V h B : ℝ} {p : State}


theorem reverse_family_of_cells (hg : 1 < γ) (hH : 512 ≤ H) :
    ∃ ε c₁ C : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < C ∧
    ∀ b ∈ Ioc (0:ℝ) ε, ∀ c ∈ Ioc (0:ℝ) c₁, ∀ L : ℝ, ∀ k₀ : ℕ → ℕ,
    (∀ n, 0 < k₀ n) → (∀ n N, k₀ n ≤ N → PrecisionRuns γ H c b L n N) →
    ReverseFamily γ c b C H := by
  have hh : 0 < H := by linarith
  obtain ⟨ε,c₁,C,hε,hc₁,hle,hC,hd⟩ := reverse_data_of_cells hg hH
  obtain ⟨δ,D,hδ,_,hs⟩ := run_system hg hh.le
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨s,hs',hphys⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  obtain ⟨r,hr,ht⟩ := trial_estimate_of_transport hg hh.le hp D
  refine ⟨min (min ε δ) (min (s/C) (r/11)),c₁,C,by positivity,hc₁,hC,?_⟩
  intro b hb c hc L k₀ hk hrun
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb.2
  obtain ⟨he,hδ'⟩ := le_min_iff.mp hb₁
  obtain ⟨hp',hr'⟩ := le_min_iff.mp hb₂
  have hpk := (closedBall_subset_closedBall (x := reference γ)
    ((le_div_iff₀' hC).mp hp')).trans hphys
  have hb₀ := hb.1
  obtain ⟨M,G,hG⟩ := ht (11*b) ⟨by positivity,(le_div_iff₀' (by norm_num : (0:ℝ)<11)).mp hr'⟩ L
  let k := fun n => max n (k₀ n)
  have hk' (n) : 0 < k n := (hk n).trans_le (le_max_right _ _)
  have hall (n N : ℕ) (hN : k n ≤ N) :
      ∃ d : ReverseData N c b, ReverseConditions γ C H d ∧
        ∀ U, FixedTrial d U → TrialEstimate γ H M (trialError c b n N) G U := by
    obtain ⟨ι,κ,ν,i₁,i₂,i₃,J,tag,F,hreg,hv,hpass,hseed,hpath,herr⟩ :=
      hrun n N ((le_max_right _ _).trans hN)
    obtain ⟨d,hd',heq⟩ := hd b ⟨hb₀,he⟩ c hc ((hk' n).trans_le hN)
      hreg hv hpass hseed hpath
    refine ⟨d,hd',?_⟩
    intro U hfix
    have hbgt : Budget 1 H (reference γ) (C*b) U := by
      obtain ⟨w,y,hy,rfl⟩ := hfix
      exact (hd'.2.2.2.2.2 w y hy).2.1
    apply hG (mul_pos hC hb₀) hpk hbgt (by unfold trialError; positivity)
    obtain ⟨x,hx,rfl⟩ := (heq U).mp hfix
    obtain ⟨hsign,hm,he'⟩ := herr x hx
    obtain ⟨sys,sign⟩ := hs b ⟨hb₀,hδ'⟩ c ⟨hc.1,hc.2.trans hle⟩ (hv x) hsign
    exact ⟨hm,Labels ι κ ν,inferInstance,(F x).A,bandsQ (F x).a (F x).d (F x).k,
      (F x).v,(F x).R,sys,sign,he'⟩
  choose d hc' hd' using hall
  exact reverse_family_of_estimates hg hh (mul_pos hC hb₀) hpk k hk'
    (fun _ => le_max_left _ _) d hc' M G hd'

end Glass
