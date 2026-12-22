import Weight12

/-! §9.1. The small exceptional contributions are estimated in the
order of limits in the paper: first fix N, then take a fine mesh. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Glass.Reverse12

variable {H₀ φ : ℝ → ℝ} {N : ℕ} {ω V E M b σ W A y : ℝ}

/-- A constant independent of cell count, time and cut gap. -/
theorem kernel_bound (hc : IsCutProfile H₀) (hf : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω, 0 < ω → ∀ gap X y t,
      ω*kernel H₀ φ ω gap X y t ≤ C*√ω := by
  obtain ⟨K,hK,hk⟩ := cutWeight_bounds hc
  have hcomp : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hf.support.trans Ioo_subset_Icc_self)
  obtain ⟨R,hR⟩ := hcomp.exists_bound_of_continuous hf.smooth.continuous
  have hp : 0 < max 1 R := one_pos.trans_le (le_max_left _ _)
  refine ⟨K*max 1 R,by positivity,?_⟩
  intro ω hw gap X y t
  have hs := sqrt_pos.mpr hw
  have hφ : φ ((X t-y)/ω) ≤ max 1 R :=
    (le_abs_self _).trans ((hR _).trans (le_max_right _ _))
  calc
    _ ≤ ω*((K/√ω)*max 1 R) := mul_le_mul_of_nonneg_left
      (mul_le_mul ((hk ω hw gap).1 t) hφ (hf.nonneg _) (by positivity)) hw.le
    _ = _ := by field_simp; rw [sq_sqrt hw.le]

def cellFactor (N : ℕ) (V C : ℝ) := 1 + ((N:ℝ)^8)^2*(2*V)^2*C

/-- Upper bound on one W_i, evaluated at any maximizer of (9.3).
The double sum is the nonnegative majorant using ordered pairs. -/
theorem cell_weight {ι : Type*} [Fintype ι] {C t W₀ u : ℝ}
    (hc : ∀ gap X y t, ω*kernel H₀ φ ω gap X y t ≤ C*√ω)
    (hC : 0 ≤ C) (hw : 0 < ω) (hw' : ω ≤ 1)
    (gap : ι → ι → ℝ) (X : ι → ℝ → ℝ) (m : ι → ℝ)
    (hm : ∀ l, 0 ≤ m l) (htot : ∑ l, m l ≤ 2*V) (hinit : W₀ ≤ ω)
    (hu : u ∈ Icc 0 ((N:ℝ)^8))
    (hW : W ≤ W₀ + ω * ∑ l, ∑ k, u^2*m l*m k*kernel H₀ φ ω (gap l k) (X l) y t) :
    W ≤ cellFactor N V C * √ω := by
  have hs : ω ≤ √ω := Real.le_sqrt_of_sq_le (by nlinarith)
  have hm0 : 0 ≤ ∑ l, m l := Finset.sum_nonneg fun l _ => hm l
  refine hW.trans ?_
  have hkey : ω * (∑ l, ∑ k, u^2*m l*m k*kernel H₀ φ ω (gap l k) (X l) y t) ≤
      u^2*(∑ l, m l)^2*(C*√ω) := by
    rw [sq (∑ l, m l)]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    apply Finset.sum_le_sum
    intro k _
    have hl := hm l
    have hk := hm k
    convert mul_le_mul_of_nonneg_left (hc (gap l k) (X l) y t)
      (by positivity : 0 ≤ u^2*m l*m k) using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ hu.1 hu.2 2) (pow_le_pow_left₀ hm0 htot 2)
    (sq_nonneg _) (sq_nonneg _)) (by positivity : 0 ≤ C*√ω)
  exact (add_le_add (hinit.trans hs) (hkey.trans hh)).trans_eq (by unfold cellFactor; ring)

def tailFactor (N : ℕ) (V C E M : ℝ) := E*4^8*cellFactor N V C/M

/-- There is no dependence on the number of cells or denominator W sum.
Only the multiplier E and the single-cell bound enter after passage. -/
theorem Schedule.stopped_target {z : ℕ → ℝ} {C m : ℝ} {i : ℕ}
    (hz : Schedule z) (hi : 1 ≤ i) (hy : -1/8 ≤ y)
    (hb : 0 < b) (hs : 0 < σ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hcell : W ≤ cellFactor N V C * √ω) (hm : m ≤ E*targetMass b σ A W y z i) :
    m ≤ tailFactor N V C E (σ*b^3)*√ω := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hden : (σ*b^3)^2 ≤ (i:ℝ)^2*((σ*b^3)^2+A) :=
    (le_add_of_nonneg_right hA).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hi'))
  have hd : max (z i-y) 0 ≤ 4 := max_le (by linarith [hz.range_bound i hi]) (by norm_num)
  refine hm.trans ?_
  unfold targetMass tailFactor
  dsimp only
  calc
    _ ≤ E*(σ*b^3*4^8*(cellFactor N V C * √ω)/(σ*b^3)^2) := by
      gcongr
      exact mul_nonneg (by positivity) (hW.trans hcell)
    _ = _ := by field_simp

/-- The same mesh threshold suffices for both exceptions in close_weights.
The estimate is uniform in all choices of label sets whose mass sum is
at most 2V. V and N remain fixed in this assertion. -/
theorem fine_mesh (N : ℕ) (hM : 0 < M) (V D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ ω : ℝ in 𝓝[>] (0:ℝ), ∀ U, U ≤ 2*V →
      let L := (N:ℝ)^8
      let δ := D*√ω
      L*N*δ ≤ M ∧ 2*L^2*N*δ*U ≤ M^2 := by
  let L := (N:ℝ)^8
  have hs : Tendsto (fun ω : ℝ => √ω) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sqrt_zero] using
      (continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have ha : Tendsto (fun ω : ℝ => L*N*(D*√ω)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (hs.const_mul D).const_mul (L*N)
  have hb : Tendsto (fun ω : ℝ => 2*L^2*N*(D*√ω)*(2*V)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (((hs.const_mul D).const_mul (2*L^2*N)).mul_const (2*V))
  filter_upwards [ha.eventually (gt_mem_nhds hM),
    hb.eventually (gt_mem_nhds (pow_pos hM 2))] with ω h₁ h₂
  intro U hU
  exact ⟨h₁.le,(mul_le_mul_of_nonneg_left hU (by positivity)).trans h₂.le⟩



section Sparse
variable {ι : Type*}

/-- If two targets meet the same left-going wave, and the second target
is within one cell of the first at its passage, their assigned cells
cannot be distinct. No upper bound on either speed is necessary. -/
theorem same_wave {x y X : ℝ} (hnear : |X-x| < ω)
    (hleft : y ≤ x) (hright : X ≤ y) : |x-y| < ω := by
  rw [abs_of_nonneg (sub_nonneg.mpr hleft)]
  linarith [(abs_lt.mp hnear).1]

/-- A fixed label's exceptional partners over *all* times. At the earlier
passage both exceptional targets are still grouped by the no-merger rule.
The hypothesis hnear records its geometric consequence. -/
theorem sparse_partners (S : Finset ι) (wave : ι → Fin N) (τ cell : ι → ℝ)
    (X : ι → ℝ → ℝ) (Y : Fin N → ℝ → ℝ)
    (hstart : ∀ l ∈ S, X l (τ l) = cell l ∧ Y (wave l) (τ l) = cell l)
    (hleft : ∀ i, AntitoneOn (Y i) (τ '' (S : Set ι)))
    (hright : ∀ l ∈ S, MonotoneOn (X l) (τ '' (S : Set ι)))
    (hgrid : ∀ l ∈ S, ∀ m ∈ S, wave l = wave m → l ≠ m → ω ≤ |cell l-cell m|)
    (hnear : ∀ l ∈ S, ∀ m ∈ S, τ l ≤ τ m → |X m (τ l)-X l (τ l)| < ω) :
    S.card ≤ N := by
  classical
  have ordered (l) (hl : l ∈ S) (m) (hm : m ∈ S) (he : wave l = wave m)
      (ht : τ l ≤ τ m) : l = m := by
    have hh := hnear l hl m hm ht
    rw [(hstart l hl).1] at hh
    have h₁ := hleft (wave m) ⟨l,hl,rfl⟩ ⟨m,hm,rfl⟩ ht
    rw [(hstart m hm).2,← he,(hstart l hl).2] at h₁
    have h₂ := hright m hm ⟨l,hl,rfl⟩ ⟨m,hm,rfl⟩ ht
    rw [(hstart m hm).1] at h₂
    by_contra hne
    exact (same_wave hh h₁ h₂).not_ge (hgrid l hl m hm he hne)
  have hinj : Set.InjOn wave (S : Set ι) := by
    intro l hl m hm he
    rcases le_total (τ l) (τ m) with h | h
    · exact ordered l hl m hm he h
    exact (ordered m hm l hl he.symm h).symm
  rw [← Finset.card_image_of_injOn hinj]
  simpa using Finset.card_le_univ (S.image wave)
/-- Verify the earlier-passage proximity from the actual cut rule (7.5).
The gap array is frozen at initial time. Each exceptional partner need
share the group only once after its assigned passage. -/
theorem sparse_from_cuts (hc : IsCutProfile H₀) (hw : 0 < ω)
    (S : Finset ι) (wave : ι → Fin N) (τ cell gap : ι → ℝ)
    (X : ι → ℝ → ℝ) (Y : Fin N → ℝ → ℝ) (ref : ℝ → ℝ)
    (hstart : ∀ l ∈ S, X l (τ l) = cell l ∧ Y (wave l) (τ l) = cell l)
    (hleft : ∀ i, AntitoneOn (Y i) (τ '' (S : Set ι)))
    (hright : ∀ l ∈ S, MonotoneOn (X l) (τ '' (S : Set ι)))
    (hgrid : ∀ l ∈ S, ∀ m ∈ S, wave l = wave m → l ≠ m → ω ≤ |cell l-cell m|)
    (hwitness : ∀ l ∈ S, ∃ s, τ l ≤ s ∧ 0 < cutWeight H₀ ω (gap l) s)
    (hdiam : ∀ l ∈ S, ∀ t ∈ τ '' (S : Set ι), 0 < cutWeight H₀ ω (gap l) t →
      |X l t-ref t| < ω/2) :
    S.card ≤ N := by
  have hclose (l) (hl : l ∈ S) (t) (ht : t ∈ τ '' (S : Set ι)) (hle : t ≤ τ l) :
      |X l t-ref t| < ω/2 := by
    obtain ⟨s,hs,hwit⟩ := hwitness l hl
    apply hdiam l hl t ht
    rw [cutWeight_pos hc hw] at hwit ⊢
    exact hwit.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (hle.trans hs) (sqrt_nonneg _)) _)
      (by positivity))
  apply sparse_partners S wave τ cell X Y hstart hleft hright hgrid
  intro l hl m hm ht
  have h₁ := hclose l hl (τ l) ⟨l,hl,rfl⟩ le_rfl
  have h₂ := hclose m hm (τ l) ⟨l,hl,rfl⟩ ht
  have h₃ := abs_sub_le (X m (τ l)) (ref (τ l)) (X l (τ l))
  rw [abs_sub_comm (ref (τ l))] at h₃
  linarith
end Sparse
end Glass.Reverse12
#print axioms Glass.Reverse12.kernel_bound
#print axioms Glass.Reverse12.cell_weight
#print axioms Glass.Reverse12.Schedule.stopped_target
#print axioms Glass.Reverse12.fine_mesh
#print axioms Glass.Reverse12.sparse_partners

#print axioms Glass.Reverse12.sparse_from_cuts
