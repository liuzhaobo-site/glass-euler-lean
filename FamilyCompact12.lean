import TrainFamily12
open Real Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain StartRow12
variable {γ ε C L V r c b δ η B : ℝ} {K : Set Point} {n m : ℕ}
  {d : TrainData n c b} {F : Path} {X : ℝ → ℝ}

theorem Passage.uniform_tracking (a : Passage d K γ δ ε C L V η r m F X)
    (hV : V ≤ B*b) :
    let M := 2*(8+B)*b
    a.x.G.Evolves γ δ M ((1/2:ℝ)^(m+1)*M) 2 K (reference γ) F := by
  intro M
  obtain ⟨M₀,B₀,hE⟩ := a.evolves
  have htotal : a.p.run.total = 2*mass a.a :=
    (congrArg (fun x : ℝ => 2*x) (a.p.walk.book.track a.p.walk.routing).cohort.stock).trans
      (congrArg (fun x : ℝ => 2*x) a.p.stock)
  have hM : a.p.run.total ≤ M := by rw [htotal]; unfold M; linarith only [a.mass_le,hV]
  have ha : a.p.run.aux ≤ (1/2:ℝ)^(m+1)*M := by
    unfold Run.aux
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  refine ⟨hE.1,hE.2.1,hE.2.2.1,hE.2.2.2.1,?_⟩
  intro j hj
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hE.2.2.2.2 j hj
  have hmass := a.p.run.mass_bounds j hj
  refine ⟨h₁,h₂,?_,hmass.2.trans ha,h₅,h₆,h₇,h₈⟩
  exact (Finset.sum_le_sum fun i _ => (sizes _).2.1).trans (hmass.1.trans hM)

end Glass.TrainMesh12

namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain StartRow12
variable {γ ε D C B L R Z J : ℝ} {K : Set Point}

theorem family_uniform (hg : 1 < γ) (hk : IsCompact K) (hB : 0 < B) :
    ∃ E α : ℝ, 0 < E ∧ 0 < α ∧ ∀ {c b : ℝ} {n : ℕ} {w : Fin n → ℝ} {f : Profile},
      0 < b → b ≤ α → 0 ≤ c → c ≤ 1 → Near 1 (reference γ) (c*b) f →
      (p : TrainFamily γ ε D C B L R Z J c b K n w f) →
      ∀ a, Budget 6 8 (reference γ) (E*b) (p.W a) ∧ LipBound 6 8 (E*b) (p.W a) := by
  obtain ⟨D,hD,go⟩ := anchored_compact hg hk
  have hp : Physical γ (reference γ) := physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ρ,hρ,hball⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  let E := 8*D*(8+B)
  have hE : 0 < E := by unfold E; positivity
  refine ⟨E,ρ/E,hE,by positivity,?_⟩
  intro c b n w f hb hb' hc0 hc hf p a
  let M := 2*(8+B)*b
  let A := 2*M
  have hM : 0 < M := by unfold M; positivity
  have hA : 0 < A := by unfold A; positivity
  have hV : B*initialSize (reference γ) f ≤ B*b :=
    (mul_le_mul_of_nonneg_left (exact_initial_size (by positivity : 0 ≤ c*b) hf).2.1 hB.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb.le hc) hB.le)
  have hEq : 2*(D*A) = E*b := by unfold A M E; ring
  have hS : closedBall (reference γ) (2*(D*A)) ⊆ {u | Physical γ u} := by
    rw [hEq]
    exact (closedBall_subset_closedBall ((le_div_iff₀' hE).mp hb')).trans hball
  obtain ⟨F,X,k,hk',hpass,hx,hlim⟩ := p.sequence a
  let δ (j : ℕ) := (R*√c*b)*mesh (k j)
  let extra (j : ℕ) := (1/2:ℝ)^(k j+1)*M
  have hd : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd' : Tendsto δ atTop (𝓝 0) := by simpa [δ] using (hd.comp hk'.tendsto_atTop).const_mul (R*√c*b)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have haux : Tendsto extra atTop (𝓝 0) := by
    simpa [extra,pow_succ,mul_assoc] using ((hpow.comp hk'.tendsto_atTop).mul_const (1/2:ℝ)).mul_const M
  have ht (j : ℕ) : AnchoredTrial γ 6 8 (δ j) M (extra j) 2 K (reference γ) (F (k j)) :=
    ((Classical.choice (hpass (k j))).uniform_tracking hV).trial 6
  have hm (j : ℕ) : M+extra j ≤ A := by
    have h := mul_le_of_le_one_left hM.le (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := k j+1))
    unfold extra A
    linarith only [h]
  obtain ⟨W,σ,hσ,hbudget,hlip,had,_,hW⟩ := go (L := 6) (T := 8) (S := 2)
    (by norm_num) (by norm_num) hA (by norm_num) hS hd' haux hm ht
  have hsame (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 8) : SliceEq 6 (W t) (p.W a t) := by
    have hi : Integrable (W t) (dx 6) := (hbudget.1 t ht').1
    have hi' : Integrable (p.W a t) (dx 6) := (p.integrable a t ht').1
    have hf (j : ℕ) : Integrable (F (k (σ j)) t) (dx 6) := by
      obtain ⟨_,_,est⟩ := anchored_estimates hg hk
      exact ((est (by norm_num) (by norm_num) (hm (σ j)) (ht (σ j))).1.2 t ht').1
    have h₁ : Tendsto (fun j => l1 6 (F (k (σ j)) t) (W t)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro e he
      filter_upwards [hW e he] with j hj
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
      exact hj t ht'
    have h₂ : Tendsto (fun j => l1 6 (F (k (σ j)) t) (p.W a t)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro e he
      filter_upwards [hσ.tendsto_atTop.eventually (hlim e he)] with j hj
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
      exact hj t ht'
    apply l1_zero_eq hi hi'
    have hzero : Tendsto (fun j => l1 6 (F (k (σ j)) t) (F (k (σ j)) t)) atTop (𝓝 0) := by
      simp [l1]
    exact tendsto_nhds_unique (l1_tendsto hf hf hi hi' h₁ h₂) hzero
  refine ⟨⟨p.integrable a,fun t ht' => ?_⟩,?_⟩
  · rw [← hEq]
    exact near_slice_eq (hbudget.2 t ht') (hsame t ht')
  intro s hs t ht'
  rw [← l1_of_eq (hsame t ht') (hsame s hs),← hEq,← show D*A*2 = 2*(D*A) by ring]
  exact hlip s hs t ht'
end Glass.TrainMesh12


