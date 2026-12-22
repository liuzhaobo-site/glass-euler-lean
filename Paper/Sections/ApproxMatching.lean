import Paper.Sections.ForwardLimit
import Paper.Sections.MatchLimit
import Paper.Sections.MatchedControl

open MeasureTheory Set Filter Metric
open scoped Topology
namespace Glass

/-- Forward trials may have varying initial values, defects in conservation
and negative entropy production. No admissibility at finite resolution. -/
def ForwardApprox (γ T : ℝ) (f : Profile) (F : ℕ → Path) : Prop :=
  Tendsto (fun n => l1 1 (F n 0) f) atTop (𝓝 0) ∧
  (∀ n, StripMeasurable 1 T (F n)) ∧
  (∃ C : ℝ, ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
    ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, l1 1 (F n t) (F n s) ≤ C*|t-s| + a n) ∧
  (∀ i : Fin 3, ∀ φ : Test, IsTest 1 T φ →
    Tendsto (fun n => weak 1 T (F n) (fun u => u i) (fun u => flux γ u i) φ) atTop (𝓝 0)) ∧
  ∀ φ : Test, IsTest 1 T φ → (∀ z, 0 ≤ φ z) →
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, weak 1 T (F n) (entropy γ) (fun _ => 0) φ ≤ e n

def TrialPair (γ T H ρ δ : ℝ) (p : State) (F R : Path) : Prop :=
  Budget 1 T p ρ F ∧ EntropyBudget γ 1 T p δ F ∧
  Budget 1 H p ρ R ∧ EntropyBudget γ 1 H p δ R ∧
  SliceEq 1 (R 0) (const p) ∧ ContactMatch γ 1 (F T) (R H)

def ApproxMatching : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ c C b₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < b₀ ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ j : ℕ, 1 ≤ j → j * b^2 ≤ c →
    ∀ f : Profile, Near 1 (reference γ) (c*j*b^3) f →
    ∃ T H : ℝ, 0 < T ∧ 0 < H ∧ T ≤ C*j ∧ H ≤ C ∧
    ∃ F R : ℕ → Path, ForwardApprox γ T f F ∧
      (∀ n, TrialPair γ T H (C*b) (C*j*b^3) (reference γ) (F n) (R n)) ∧
      ∃ M : ℝ, ∃ D : Test → ℝ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
        ∀ n, TrialEstimate γ H M (η n) D (R n)

variable {γ T H ρ δ : ℝ} {p : State} {f : Profile} {F R : ℕ → Path}

private theorem from_trials {U : Path} {T : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, l1 1 (F n t) (U t) < ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => l1 1 (F n t) (U t)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h ε he] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
  exact hn t ht

private theorem trial_physical {U : Path} {T : ℝ}
    (hu : Admissible γ 1 T U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂dx 1, Physical γ (U t x) := by
  obtain ⟨_,_,hs,hv⟩ := hu.2.1
  exact (hv t ht).mono fun _ h => hs h

theorem match_trials (hg : 1 < γ) (ht : 0 < T) (hh : 0 < H) (hr : 0 < ρ)
    (hp : closedBall p ρ ⊆ {u | Physical γ u}) (hi : Integrable f (dx 1))
    (hf : ForwardApprox γ T f F)
    (h : ∀ n, TrialPair γ T H ρ δ p (F n) (R n))
    {M : ℝ} {D : Test → ℝ} {η : ℕ → ℝ} (ha : Tendsto η atTop (𝓝 0))
    (he : ∀ n, TrialEstimate γ H M (η n) D (R n)) :
    Matched γ 1 T H ρ δ p f := by
  obtain ⟨hinit,hmeas,⟨C,a,h₁,h₂⟩,hf₁,hf₂⟩ := hf
  obtain ⟨U,k,hk,hb,hu,hl⟩ := forward_limit hg ht hr hp (V := F)
    (fun n => (h n).1) h₁ h₂ hmeas hf₁ hf₂
  have hA (t : ℝ) : Tendsto (fun n => t*η (k n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (ha.comp hk.tendsto_atTop).const_mul t
  have hw (i : Fin 3) (φ : Test) (hx : IsTest 1 H φ) :
      Tendsto (fun n => weak 1 H (R (k n)) (fun u => u i) (fun u => -(flux γ u i)) φ)
        atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n => D φ * η (k n)) (fun n => (he (k n)).2.2.1 i φ hx) (hA _)
  have hE (φ : Test) (hx : IsTest 1 H φ) (hn : ∀ z, 0 ≤ φ z) :
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, e n ≤ weak 1 H (R (k n)) (entropy γ) (fun _ => 0) φ :=
    ⟨fun n => -(D φ * η (k n)),by simpa using (hA (D φ)).neg,
      fun n => (he (k n)).2.2.2 φ hx hn⟩
  obtain ⟨W,σ,hσ,bw,lw,had,hl'⟩ :=
    entropy_trial_limit hg one_pos hh hr hp (V := R ∘ k)
      (fun n => (h (k n)).2.2.1.2) (hA M) (fun n => (he (k n)).2.1)
      (fun n => (he (k n)).1) hw hE
  have hrev : MapsTo (fun t => H-t) (Icc 0 H) (Icc 0 H) :=
    fun t h => ⟨sub_nonneg.mpr h.2,sub_le_self H h.1⟩
  have hv (t) (ht' : t ∈ Icc 0 H) : ∀ᵐ x ∂dx 1, Physical γ (W t x) := by
    simpa only [sub_sub_cancel] using trial_physical had (hrev ht')
  have bW : Budget 1 H p ρ (fun t => W (H-t)) := by
    refine ⟨?_,fun t ht' => bw.2 _ (hrev ht')⟩
    intro t ht'
    have hc' : Continuous (fun t : ℝ => H-t) := continuous_const.sub continuous_id
    exact ⟨(bw.1 _ (hrev ht')).1,(bw.1 _ (hrev ht')).2.comp
      (hc'.continuousWithinAt.tendsto_nhdsWithin hrev)⟩
  have h₀ : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr hh.le
  have h₃ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr ht.le
  have h₄ : T ∈ Icc 0 T := right_mem_Icc.mpr ht.le
  have h₅ : H ∈ Icc 0 H := right_mem_Icc.mpr hh.le
  have hf' := fun {t} (ht' : t ∈ Icc 0 T) => from_trials (F := F ∘ k) hl ht'
  have hr' := fun {t} (ht' : t ∈ Icc 0 H) => from_trials (F := R ∘ k ∘ σ) hl' ht'
  refine ⟨U,_,hu,had,hb,bW,?_,?_,?_,?_,?_⟩
  · intro t h'
    exact (slice_bounds_closed hg one_pos hr (hb.1 t h').1 (trial_physical hu h')
      (fun n => (h (k n)).1.2 t h') (fun n => (h (k n)).2.1 t h') (hf' h')).2
  · intro t h'
    have ht' := hrev h'
    exact (slice_bounds_closed hg one_pos hr (bw.1 _ ht').1 (hv _ ht')
      (fun n => (h (k (σ n))).2.2.1.2 _ ht') (fun n => (h (k (σ n))).2.2.2.1 _ ht')
      (hr' ht')).2
  · apply l1_zero_eq (hb.1 _ h₃).1 hi
    have hz : Tendsto (fun _ : ℕ => l1 1 f f) atTop (𝓝 0) := by
      simp [l1]
    exact tendsto_nhds_unique (l1_tendsto (F := fun n => F (k n) 0) (G := fun _ => f)
      (fun n => ((h (k n)).1.1 _ h₃).1) (fun _ => hi) (hb.1 _ h₃).1 hi (hf' h₃) hz)
      (hinit.comp hk.tendsto_atTop)
  · simp only [sub_zero]
    exact contact_closed (F := fun n => F (k (σ n)) T) (G := fun n => R (k (σ n)) H)
      hg one_pos (trial_physical hu h₄) (hv H h₅)
      (fun n => ((h (k (σ n))).1.1 T h₄).1) (fun n => ((h (k (σ n))).2.2.1.1 H h₅).1)
      (hb.1 T h₄).1 (bw.1 H h₅).1 ((hf' h₄).comp hσ.tendsto_atTop)
      (hr' h₅) (fun n => (h (k (σ n))).2.2.2.2.2)
  · simp only [sub_self]
    exact slice_eq_closed (bw.1 _ h₀).1 (fun n => ((h (k (σ n))).2.2.1.1 _ h₀).1)
      (hr' h₀) (fun n => (h (k (σ n))).2.2.2.2.1)

theorem matched_from_approx (hf : ApproxMatching) : MatchedControl := by
  intro γ hg
  obtain ⟨c,C,b₀,hc,hC,hb₀,hs⟩ := hf γ hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨s,hs',hphys⟩ := nhds_basis_closedBall.mem_iff.mp
    ((physical_open hg).mem_nhds (show reference γ ∈ {u | Physical γ u} from hp))
  refine ⟨c,C,min b₀ (s / C),hc,hC,by positivity,?_⟩
  intro b hb hsmall j hj hc' f h
  obtain ⟨hb',hb''⟩ := le_min_iff.mp hsmall
  have hpk := (closedBall_subset_closedBall (x := reference γ)
    ((le_div_iff₀' hC).mp hb'')).trans hphys
  obtain ⟨T,H,ht,hh,ht',hh',F,R,ha,hp',M,D,η,hη,he⟩ := hs b hb hb' j hj hc' f h
  exact ⟨T,H,ht,hh,ht',hh',match_trials hg ht hh (mul_pos hC hb) hpk h.1 ha hp' hη he⟩

theorem all_from_approx (hf : ApproxMatching) :
    TerminationTarget ∧ LocalTarget ∧ GlobalTarget :=
  all_from_matched (matched_from_approx hf)

end Glass
