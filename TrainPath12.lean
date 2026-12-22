import Finish12
namespace Glass.Walk12
open Initial12 Evolution12 New12 Set Filter MeasureTheory
open scoped Topology
variable {γ : ℝ} {K : Set Point}

theorem train (hg : 1 < γ) (hk : IsCompact K) (ho : K ∈ 𝓝 (base γ)) :
    ∃ a Z : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < Z ∧
    ∀ {n : ℕ} {c b : ℝ} {f : Profile} (h : TrainData n c b),
    let g := fun x => New12.train γ b h.w h.z f (x-3)
    0 < b → b ≤ a → c ≤ 1 → Near 1 (reference γ) b f →
    ∃ U : Path, Admissible γ 4 8 U ∧ TimeLip 4 8 U ∧ SliceEq 4 (U 0) g ∧
      New12.TrialBounds γ b Z f U := by
  obtain ⟨D,ε,H⟩ := box hg hk ho
  obtain ⟨r,C,hr,hC,solve⟩ := Chain.resolve H hk
  obtain ⟨ρ,B,J,R,hρ,hρ',hB,hJ,hR,hs⟩ := StartRow12.train_initial H hC.le hr
  have hR' : 0 < 4*B*R := by positivity
  obtain ⟨η,Z,hη,_,hZ,hsol⟩ := New12.train_solution hg hk hJ hR'
  refine ⟨min ρ η,Z,lt_min hρ hη,(min_le_left _ _).trans hρ',hZ,?_⟩
  intro n c b f h g hb hb' hc hf
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb'
  obtain ⟨hV,_,hrg,e,he,hinit⟩ := hs h hb hb₁ hc hf
  have hd (m) : 0 < mesh m := by unfold mesh; positivity
  let M := 2*B*full γ g
  let aux := fun k : ℕ => (1/2:ℝ)^(k+1)*M
  have hM : 0 ≤ M := mul_nonneg (by positivity) hV.1
  have hM' : M ≤ 2*B*(R*b) := mul_le_mul_of_nonneg_left hV.2 (by positivity)
  have rr (k : ℕ) : Resolved γ 4 (mesh k) M 2 (J*moving γ g) (J*full γ g) D K k g (e k) := by
    obtain ⟨a,v,ha,hsm,hm,hac,hvar,err⟩ := hinit k _ (hd k)
    exact solve k (hd k) ha hsm (hm.trans hrg) hm hac hvar err
  choose F hF herr using fun k => resolved_tracking hg (hd k).le H.lip (rr k)
  have hbnd (k) : M + aux k ≤ 4*B*R*b := by
    have hl : aux k ≤ M := mul_le_of_le_one_left hM
      (pow_le_one₀ (by norm_num) (by norm_num))
    linarith only [hl,hM']
  have hb₀ : Tendsto aux atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    simpa only [aux,pow_succ,zero_mul] using (hpow.mul_const (1/2:ℝ)).mul_const M
  exact hsol (δ := mesh) (M := M) h hb hb₂ hc hf (by norm_num : (0:ℝ) ≤ 2)
    tendsto_one_div_add_atTop_nhds_zero_nat hb₀ (fun k => by unfold aux; positivity)
    hbnd hF (squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) herr he)

end Glass.Walk12

