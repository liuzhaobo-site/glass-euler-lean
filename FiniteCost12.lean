import GeneratedLimit12

/-! Comparison of two genuinely different meshes suffices. An arbitrary
vanishing residual is allowed for each of the two runs. -/
noncomputable section
open Real Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain StartRow12
variable {γ ε C B L R c b M : ℝ} {K : Set Point} {n m : ℕ}
    {F W U : Path} {e : ℕ → ℝ}

def FinitePath (γ ε C B L R c b : ℝ) (K : Set Point) (n m : ℕ) (F : Path) :=
  ∃ (d : TrainData n c b) (V : ℝ) (X : ℝ → ℝ), V ≤ B*b ∧
    Nonempty (Passage d K γ ((R*√c*b)*mesh m) ε C L V (mesh m/2) (R*√c*b) m F X)

def FiniteEstimate (γ ε C B L R c b : ℝ) (K : Set Point) (n : ℕ) (M : ℝ) (e : ℕ → ℝ) :=
  ∀ {m m' : ℕ} {F F' : Path},
    FinitePath γ ε C B L R c b K n m F → FinitePath γ ε C B L R c b K n m' F' →
    ∀ t ∈ Icc (0:ℝ) 8, l1 6 (F t) (F' t) ≤ M*l1 6 (F 0) (F' 0) + e m + e m'

theorem FinitePath.integrable (h : FinitePath γ ε C B L R c b K n m F)
    (hg : 1 < γ) (hk : IsCompact K) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8) :
    Integrable (F t) (dx 6) := by
  obtain ⟨d,V,X,_,⟨p⟩⟩ := h
  obtain ⟨M,T,he⟩ := p.evolves
  obtain ⟨_,_,est⟩ := anchored_estimates hg hk
  exact ((est (by norm_num) (by norm_num) le_rfl (he.trial 6)).1.2 t ht).1

theorem Generated.approximants (h : Generated γ ε C B L R c b K n W) :
    ∃ (k : ℕ → ℕ) (F : ℕ → Path), Tendsto k atTop atTop ∧
      (∀ i, FinitePath γ ε C B L R c b K n (k i) (F i)) ∧
      ∀ t ∈ Icc (0:ℝ) 8, Tendsto (fun i => l1 6 (F i t) (W t)) atTop (𝓝 0) := by
  choose k d V F X hk hV hp hl using fun i : ℕ => h i (mesh i) (by unfold mesh; positivity)
  refine ⟨k,F,tendsto_atTop_mono hk tendsto_id,fun i => ⟨d i,V i,X i,hV i,hp i⟩,?_⟩
  intro t ht
  exact squeeze_zero (fun _ => l1_nonneg _ _ _) (fun i => (hl i t ht).le)
    (show Tendsto mesh atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)

theorem FiniteEstimate.limit (h : FiniteEstimate γ ε C B L R c b K n M e)
    (hg : 1 < γ) (hk : IsCompact K) (he : Tendsto e atTop (𝓝 0))
    (hu : TimeContinuous 6 8 U) (hw : TimeContinuous 6 8 W)
    (hU : Generated γ ε C B L R c b K n U) (hW : Generated γ ε C B L R c b K n W)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8) : l1 6 (U t) (W t) ≤ M*l1 6 (U 0) (W 0) := by
  obtain ⟨k,F,hk₁,hF,h₁⟩ := hU.approximants
  obtain ⟨j,G,hk₂,hG,h₂⟩ := hW.approximants
  have lim (r : ℝ) (hr : r ∈ Icc (0:ℝ) 8) :=
    l1_tendsto (F := fun i => F i r) (G := fun i => G i r)
      (fun i => (hF i).integrable hg hk r hr) (fun i => (hG i).integrable hg hk r hr)
      (hu r hr).1 (hw r hr).1 (h₁ r hr) (h₂ r hr)
  have hcost := (((lim 0 (by norm_num)).const_mul M).add (he.comp hk₁)).add (he.comp hk₂)
  rw [add_zero,add_zero] at hcost
  exact le_of_tendsto_of_tendsto' (lim t ht) hcost (fun i => h (hF i) (hG i) t ht)

theorem FiniteEstimate.identified (h : FiniteEstimate γ ε C B L R c b K n M e)
    (hg : 1 < γ) (hk : IsCompact K) (he : Tendsto e atTop (𝓝 0)) :
    Identified γ ε C B L R c b K n := by
  intro U W _ _ hu hw hU hW hs t ht
  have hx := h.limit hg hk he hu hw hU hW t ht
  have hzero : l1 6 (U 0) (W 0) = 0 := by rw [l1_of_eq hs EventuallyEq.rfl]; simp [l1]
  rw [hzero,mul_zero] at hx
  exact l1_zero_eq (hu _ ht).1 (hw _ ht).1 (hx.antisymm (l1_nonneg _ _ _))

/-- Discrete comparison with additive defects and no factor depending
on the number of binary interactions. -/
theorem interaction_sum (N : ℕ) (p q r : ℕ → ℝ)
    (hp : ∀ i < N, 0 ≤ p i) (hq : ∀ i < N, 0 ≤ q i)
    (hr : ∀ i < N, 0 ≤ r i)
    (h : ∀ i < N, p (i+1) ≤ (1+q i)*p i + r i) :
    p N ≤ exp (∑ i ∈ Finset.range N, q i) *
      (p 0 + ∑ i ∈ Finset.range N, r i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hi := ih (fun i h => hp i (by omega)) (fun i h => hq i (by omega))
      (fun i h => hr i (by omega)) (fun i h' => h i (by omega))
    have he : 1 + q N ≤ exp (q N) := by rw [add_comm]; exact add_one_le_exp _
    have he' : 1 ≤ exp (∑ i ∈ Finset.range (N+1), q i) :=
      one_le_exp_iff.mpr (Finset.sum_nonneg fun _ h => hq _ (Finset.mem_range.mp h))
    refine (h N (Nat.lt_succ_self N)).trans ?_
    have hm := mul_le_mul he hi (hp N (Nat.lt_succ_self N)) (exp_pos _).le
    have hn := mul_le_mul_of_nonneg_right he' (hr N (Nat.lt_succ_self N))
    rw [one_mul] at hn
    refine (add_le_add hm hn).trans_eq ?_
    simp only [Finset.sum_range_succ,exp_add]
    ring

def InteractionEstimate (γ ε C B L R c b : ℝ) (K : Set Point) (n : ℕ)
    (M I : ℝ) (e : ℕ → ℝ) :=
  ∀ {m m' : ℕ} {F F' : Path},
    FinitePath γ ε C B L R c b K n m F → FinitePath γ ε C B L R c b K n m' F' →
    ∀ t ∈ Icc (0:ℝ) 8, ∃ (N : ℕ) (p q r : ℕ → ℝ),
      (∀ i ≤ N, 0 ≤ p i) ∧ (∀ i < N, 0 ≤ q i) ∧ (∀ i < N, 0 ≤ r i) ∧
      (∀ i < N, p (i+1) ≤ (1+q i)*p i + r i) ∧
      p 0 ≤ M*l1 6 (F 0) (F' 0) ∧ (∑ i ∈ Finset.range N, q i) ≤ I ∧
      (∑ i ∈ Finset.range N, r i) ≤ e m + e m' ∧ l1 6 (F t) (F' t) ≤ p N

theorem InteractionEstimate.finite {I : ℝ} (h : InteractionEstimate γ ε C B L R c b K n M I e) :
    FiniteEstimate γ ε C B L R c b K n (exp I*M) (fun i => exp I * e i) := by
  intro m m' F G hF hG t ht
  obtain ⟨N,p,q,r,hp,hq,hr,step,hstart,hcost,herr,hend⟩ := h hF hG t ht
  refine (hend.trans (interaction_sum _ _ _ _ (fun i h => hp i h.le) hq hr step)).trans ?_
  have hpos := add_nonneg (hp 0 (Nat.zero_le _)) (Finset.sum_nonneg fun _ h =>
    hr _ (Finset.mem_range.mp h))
  exact (mul_le_mul (exp_le_exp.mpr hcost) (add_le_add hstart herr) hpos
    (exp_pos _).le).trans_eq (by ring)

end Glass.TrainMesh12
