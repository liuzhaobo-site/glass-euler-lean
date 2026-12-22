import FamilyCompact12

/-! Closedness and compactness for limits of genuine marked runs.
The limit in this criterion must itself be approximable by actual
Passages. Arbitrary entropy solutions on the open strip do not enter
the uniqueness assumption. -/
noncomputable section
open Real Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain StartRow12
variable {γ ε C B L R c b : ℝ} {K : Set Point} {n : ℕ} {f : Profile}

def Generated (γ ε C B L R c b : ℝ) (K : Set Point) (n : ℕ) (W : Path) : Prop :=
  ∀ N : ℕ, ∀ τ : ℝ, 0 < τ →
    ∃ (m : ℕ) (d : TrainData n c b) (V : ℝ) (F : Path) (X : ℝ → ℝ),
      N ≤ m ∧ V ≤ B*b ∧
      Nonempty (Passage d K γ ((R*√c*b)*mesh m) ε C L V (mesh m/2) (R*√c*b) m F X) ∧
      ∀ t ∈ Icc (0:ℝ) 8, l1 6 (F t) (W t) < τ

def Identified (γ ε C B L R c b : ℝ) (K : Set Point) (n : ℕ) : Prop :=
  ∀ U W : Path, Admissible γ 6 8 U → Admissible γ 6 8 W →
    TimeContinuous 6 8 U → TimeContinuous 6 8 W →
    Generated γ ε C B L R c b K n U → Generated γ ε C B L R c b K n W →
    SliceEq 6 (U 0) (W 0) → ∀ t ∈ Icc (0:ℝ) 8, SliceEq 6 (U t) (W t)

set_option maxHeartbeats 700000 in
theorem generated_compact (hg : 1 < γ) (hk : IsCompact K) (hB : 0 < B) :
    ∃ α : ℝ, 0 < α ∧
    ∀ {c b ε C L R : ℝ} {n : ℕ} {W : ℕ → Path} {f : Profile},
      0 < b → b ≤ α → (∀ i, TimeContinuous 6 8 (W i)) →
      (∀ i, Generated γ ε C B L R c b K n (W i)) →
      Integrable f (dx 6) → Tendsto (fun i => l1 6 (W i 0) f) atTop (𝓝 0) →
      ∃ (U : Path) (σ : ℕ → ℕ), StrictMono σ ∧ Admissible γ 6 8 U ∧
        TimeContinuous 6 8 U ∧ Generated γ ε C B L R c b K n U ∧ SliceEq 6 (U 0) f ∧
        ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop, ∀ t ∈ Icc (0:ℝ) 8, l1 6 (W (σ i) t) (U t) < τ := by
  obtain ⟨D,hD,go⟩ := anchored_compact hg hk
  have hp : Physical γ (reference γ) := physical_conserved hg
    (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ρ,hρ,hball⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  let E := 8*D*(8+B)
  have hE : 0 < E := by unfold E; positivity
  refine ⟨ρ/E,by positivity,?_⟩
  intro c b ε C L R n W f hb hb' hW hgen hf hinit
  let M := 2*(8+B)*b
  let A := 2*M
  have hM : 0 < M := by unfold M; positivity
  have hA : 0 < A := by unfold A; positivity
  have hS : closedBall (reference γ) (2*(D*A)) ⊆ {u | Physical γ u} := by
    rw [show 2*(D*A) = E*b by unfold A M E; ring]
    exact (closedBall_subset_closedBall ((le_div_iff₀' hE).mp hb')).trans hball
  have hmesh (i : ℕ) : 0 < mesh i := by unfold mesh; positivity
  choose k d V F X hk' hV hpass hlim using fun i => hgen i i _ (hmesh i)
  have hk₀ : Tendsto k atTop atTop := tendsto_atTop_mono hk' tendsto_id
  let δ (j : ℕ) := (R*√c*b)*mesh (k j)
  let extra (j : ℕ) := (1/2:ℝ)^(k j+1)*M
  have hd : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd' : Tendsto δ atTop (𝓝 0) := by simpa [δ] using (hd.comp hk₀).const_mul (R*√c*b)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have haux : Tendsto extra atTop (𝓝 0) := by
    simpa [extra,pow_succ,mul_assoc] using ((hpow.comp hk₀).mul_const (1/2:ℝ)).mul_const M
  have ht (j : ℕ) : AnchoredTrial γ 6 8 (δ j) M (extra j) 2 K (reference γ) (F j) :=
    ((Classical.choice (hpass j)).uniform_tracking (hV j)).trial 6
  have hm (j : ℕ) : M+extra j ≤ A := by
    have h := mul_le_of_le_one_left hM.le (pow_le_one₀
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := k j+1))
    unfold extra A
    linarith only [h]
  have hi (i : ℕ) (t : ℝ) (h : t ∈ Icc (0:ℝ) 8) : Integrable (F i t) (dx 6) := by
    obtain ⟨_,_,est⟩ := anchored_estimates hg hk
    exact ((est (by norm_num) (by norm_num) (hm i) (ht i)).1.2 t h).1
  have h₀ : (0:ℝ) ∈ Icc 0 8 := by norm_num
  have hini : Tendsto (fun i => l1 6 (F i 0) f) atTop (𝓝 0) := by
    have h' := hd.add hinit
    rw [add_zero] at h'
    exact squeeze_zero (fun _ => l1_nonneg _ _ _) (fun i =>
      (l1_tri (hi i 0 h₀) (hW i 0 h₀).1 hf).trans
        (add_le_add (hlim i 0 h₀).le le_rfl)) h'
  obtain ⟨U,σ,hσ,hu,_,ha,hstart,hU⟩ := go (L := 6) (T := 8) (S := 2)
    (by norm_num) (by norm_num) hA (by norm_num) hS hd' haux hm ht
  refine ⟨U,σ,hσ,ha,hu.1,?_,hstart f hf hini,?_⟩
  · intro N τ hτ
    obtain ⟨i,hi',hτ'⟩ := ((hσ.tendsto_atTop.eventually (eventually_ge_atTop N)).and
      (hU τ hτ)).exists
    exact ⟨k (σ i),d (σ i),V (σ i),F (σ i),X (σ i),hi'.trans (hk' _),hV _,hpass _,hτ'⟩
  intro τ hτ
  filter_upwards [hU _ (half_pos hτ),(hd.comp hσ.tendsto_atTop).eventually
    (gt_mem_nhds (half_pos hτ))] with i h₁ h₂
  intro t ht'
  have hz := l1_tri (hW (σ i) t ht').1 (hi (σ i) t ht') (hu.1 t ht').1
  rw [l1_swap 6 (W (σ i) t) (F (σ i) t)] at hz
  exact hz.trans_lt ((add_lt_add ((hlim (σ i) t ht').trans h₂) (h₁ t ht')).trans_eq
    (add_halves τ))

theorem generated_stability (hg : 1 < γ) (hk : IsCompact K) (hB : 0 < B) :
    ∃ α : ℝ, 0 < α ∧
    ∀ {c b ε C L R : ℝ} {n : ℕ},
      0 < b → b ≤ α → Identified γ ε C B L R c b K n →
    ∀ U : Path, Admissible γ 6 8 U → TimeContinuous 6 8 U → Generated γ ε C B L R c b K n U →
    ∀ τ : ℝ, 0 < τ → ∃ δ : ℝ, 0 < δ ∧ ∀ W : Path,
      TimeContinuous 6 8 W → Generated γ ε C B L R c b K n W →
      l1 6 (U 0) (W 0) ≤ δ → ∀ t ∈ Icc (0:ℝ) 8, l1 6 (U t) (W t) ≤ τ := by
  obtain ⟨α,hα,compact⟩ := generated_compact hg hk hB
  refine ⟨α,hα,?_⟩
  intro c b ε C L R n hb hb' unique U hu ht hg' τ hτ
  by_contra! bad
  choose W hw hgen hδ t h₁ h₂ using fun i : ℕ =>
    bad (mesh i) (by unfold mesh; positivity)
  have h₀ : (0:ℝ) ∈ Icc 0 8 := by norm_num
  have hd : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun i => l1 6 (W i 0) (U 0)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => l1_nonneg _ _ _)
      (fun i => (l1_swap 6 _ _).trans_le (hδ i)) hd
  obtain ⟨V,σ,_,ha,hV,hgV,hs,h⟩ := compact hb hb' hw hgen (ht 0 h₀).1 hlim
  have he := unique V U ha hu hV ht hgV hg' hs
  obtain ⟨i,hi⟩ := (h τ hτ).exists
  have hz := hi (t (σ i)) (h₁ (σ i))
  rw [l1_of_eq EventuallyEq.rfl (he _ (h₁ (σ i))),l1_swap] at hz
  exact (h₂ (σ i)).not_ge hz.le

end Glass.TrainMesh12
