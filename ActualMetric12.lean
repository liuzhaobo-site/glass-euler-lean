import WeightPlan12

/-! A local, one-front inequality on primitive states implies the
comparison estimate for the actual finite Euler histories, with
arbitrary different meshes, events and auxiliary fronts. -/
noncomputable section
open Set Real MeasureTheory
namespace Glass.MixedGrid12
open New12 Initial12 Evolution12 Evolution12.Run

def equilibrium (γ : ℝ) : Point := (0,0,entropy γ (reference γ))
def good (γ ρ : ℝ) (K : Set Point) (p : Point) :=
  p ∈ insert (equilibrium γ) K ∧ ‖p-equilibrium γ‖ ≤ ρ

structure LocalMetric (γ ρ κ D M T : ℝ) (K : Set Point) where
  q : Connector
  c : Connector
  zero : ZeroConnector q
  reserve : 0 ≤ κ
  scale : 0 < D
  factor : 0 ≤ M
  charge : 0 < T
  state : ∀ p, good γ ρ K p → ∀ r, good γ ρ K r →
    let Z := D * ∑ i, |q p r i|
    ‖rowGas γ p - rowGas γ r‖ ≤ Z ∧ Z ≤ M*‖rowGas γ p - rowGas γ r‖
  cross : ∀ {d : Bool} {p r p' r' : Point} {s δ H : ℝ} {f : SliceFront}
      {P Q : Fin 3 → ℝ → ℝ},
    good γ ρ K p → good γ ρ K r → good γ ρ K p' → good γ ρ K r' →
    (if d then f.OnRow γ δ 2 K p p' s ∧ r' = r
     else f.OnRow γ δ 2 K r r' s ∧ p' = p) →
    (∀ j, ReservePair H (size f) (fun v => sideDelta d j v (family f)) (P j) (Q j)) →
    0 ≤ δ → |s| ≤ 2 → SignedMotion f s → size f ≤ ρ → κ*H ≤ 1 →
    (∑ j, priced κ (Q j) s (c p' r' j) (q p' r' j)) -
    (∑ j, priced κ (P j) s (c p r j) (q p r j)) ≤ T*(δ*f.physicalMass+f.extra)

variable {G H : FrontHistory}
  {ι η : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  {γ X δ C δ' C' κ T M D A A' B B' ρ L F W : ℝ} {K : Set Point} {m m' k l : ℕ}
  {U V : Path}
  (a : Run G ι γ X δ C 2 K m) (b : Run H η γ X δ' C' 2 K m')

theorem front_size (hk : k ≤ G.N) (i : Fin (G.b k).m) :
    size ((G.b k).f i) ≤ a.total :=
  (Finset.single_le_sum (f := fun j => size ((G.b k).f j)) (fun _ _ => (sizes _).1)
    (Finset.mem_univ i)).trans (a.mass_bounds k hk).1

include a in
theorem state_good (hw : Evolution12.WaveConstant γ W K) (hρ : (W+1)*a.total ≤ ρ)
    (hk : k ≤ G.N) (j : ℕ) (hj : j ≤ (G.b k).m) :
    good γ ρ K ((G.b k).p j) := by
  let z := G.b k
  have hp : z.p 0 = equilibrium γ := (a.tails k hk).1
  constructor
  · cases j with
    | zero => exact Or.inl hp
    | succ j =>
      let i : Fin z.m := ⟨j,hj⟩
      have h : (z.f i).OnRow γ δ 2 K (z.p j) (z.p (j+1)) (z.s i) := a.accuracy k hk i
      right
      cases hf : z.f i with
      | auxiliary e =>
        rw [hf] at h
        exact h.2.1
      | wave p n σ =>
        rw [hf] at h
        change z.p (j+1) ∈ K
        rw [h.2.1]
        exact h.2.2.2.1
  have h₀ := hw.1
  have he : (∑ i : Fin z.m, ‖z.p (i.val+1)-z.p i.val‖) ≤ ρ := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (a.mass_bounds k hk).1
      (show 0 ≤ W+1 by positivity)).trans hρ)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h : (z.f i).OnRow γ δ 2 K (z.p i.val) (z.p (i.val+1)) (z.s i) := a.accuracy k hk i
    change _ ≤ (W+1)*size (z.f i)
    cases hf : z.f i with
    | auxiliary e =>
      rw [hf] at h
      rw [h.2.2.1,size,SliceFront.physicalMass,SliceFront.extra,zero_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    | wave p n σ =>
      rw [hf] at h
      rw [h.2.1,size,SliceFront.physicalMass,SliceFront.extra,add_zero]
      exact (hw.2 n _ h.2.2.1 σ h.2.2.2.2.1).trans
        (mul_le_mul_of_nonneg_right (lt_add_one _).le (abs_nonneg _))
  rw [Fin.sum_univ_eq_sum_range (fun n => ‖z.p (n+1)-z.p n‖)] at he
  change ‖z.p j-equilibrium γ‖ ≤ ρ
  rw [← hp,← Finset.sum_range_sub z.p j]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hj) (fun _ _ _ => norm_nonneg _)).trans he)

variable (e : LocalMetric γ ρ κ D M T K)

theorem LocalMetric.one (hw : WaveConstant γ W K)
    (ha : (W+1)*a.total ≤ ρ) (hb : (W+1)*b.total ≤ ρ)
    (hd : 0 ≤ δ) (hd' : 0 ≤ δ') (hc : κ*(a.total+b.total) ≤ 1) :
    OneFront a b e.q e.c κ T := by
  have h₀ := hw.1
  have h₁ := (le_mul_of_one_le_left a.total_nonneg (show 1 ≤ W+1 by linarith)).trans ha
  have h₂ := (le_mul_of_one_le_left b.total_nonneg (show 1 ≤ W+1 by linarith)).trans hb
  constructor
  · intro k hk l hl j y hy
    exact e.cross (d := true) (f := (G.b k).f j) (s := (G.b k).s j) (δ := δ)
      (state_good a hw ha hk _ j.isLt.le) (state_good b hw hb hl y hy)
      (state_good a hw ha hk _ j.isLt) (state_good b hw hb hl y hy)
      ⟨a.accuracy k hk j,rfl⟩ (reservePair_left a b hk l j y) hd
      (a.speed k hk j).1 (a.speed k hk j).2.1 ((front_size a hk j).trans h₁) hc
  intro k hk l hl x hx j
  exact e.cross (d := false) (f := (H.b l).f j) (s := (H.b l).s j) (δ := δ')
    (state_good a hw ha hk x hx) (state_good b hw hb hl _ j.isLt.le)
    (state_good a hw ha hk x hx) (state_good b hw hb hl _ j.isLt)
    ⟨b.accuracy l hl j,rfl⟩ (reservePair_right a b k hl x j) hd'
    (b.speed l hl j).1 (b.speed l hl j).2.1 ((front_size b hl j).trans h₂) hc

theorem LocalMetric.equiv (hw : WaveConstant γ W K)
    (ha : (W+1)*a.total ≤ ρ) (hb : (W+1)*b.total ≤ ρ) :
    EquivRows a b (scaleQ D e.q) M := by
  constructor
  intro k hk l hl x hx y hy
  dsimp only [scaleQ]
  simp only [abs_mul,abs_of_pos e.scale,← Finset.mul_sum]
  exact e.state _ (state_good a hw ha hk x hx) _ (state_good b hw hb hl y hy)

include e in
theorem LocalMetric.whole (hg : 1 < γ) (hw : WaveConstant γ W K)
    (hL : L ≤ 1) (hρ : (W+1)*L ≤ ρ) (hc : κ*(L+L) ≤ 1) (X : ℝ) :
    WholeComparison γ X L K (2*M+8*(D*T)) := by
  rintro δ B δ' B' U V ⟨G,ι,fi,de,C,A,m,a,ha,hA,hu⟩
    ⟨H,η,fj,df,C',A',m',b,hb,hA',hv⟩ t ht
  have h₀ := hw.1
  have ha' := (mul_le_mul_of_nonneg_left (ha.trans hA) (show 0 ≤ W+1 by positivity)).trans hρ
  have hb' := (mul_le_mul_of_nonneg_left (hb.trans hA') (show 0 ≤ W+1 by positivity)).trans hρ
  have hc' := (mul_le_mul_of_nonneg_left (add_le_add (ha.trans hA) (hb.trans hA')) e.reserve).trans hc
  have h := (e.one a b hw ha' hb' hu.1 hv.1 hc').scaled e.scale
  have hp := h.plan hu hv hg (zero_scale e.zero D) (e.equiv a b hw ha' hb') (hA.trans hL)
    (hA'.trans hL) (mul_nonneg e.scale.le e.charge.le) e.reserve hc'
  refine (hp.compare hu hv t ht).trans ?_
  have he (f : SliceFront) : 0 ≤ f.extra := by cases f <;> simp [SliceFront.extra]
  have hB := (Finset.sum_nonneg (fun i _ => he ((G.b 0).f i))).trans
    (hu.2.2.2.2 0 (Nat.zero_le _)).2.2.2.1
  have hB' := (Finset.sum_nonneg (fun i _ => he ((H.b 0).f i))).trans
    (hv.2.2.2.2 0 (Nat.zero_le _)).2.2.2.1
  have hr := add_nonneg (add_nonneg hu.1 hB) (add_nonneg hv.1 hB')
  have hz : 0 ≤ Evolution12.whole (U 0) (V 0) := integral_nonneg (fun _ => norm_nonneg _)
  have hT := mul_nonneg e.scale.le e.charge.le
  linarith only [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hT hr),
    mul_nonneg e.factor hr,mul_nonneg hT hz]

include e in
theorem LocalMetric.small_comparison (hg : 1 < γ) (hr : 0 < ρ) (hk : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ L : ℝ, 0 < L → L ≤ r →
      (∃ T : ℝ, 0 < T ∧ Comparison γ 1 1 L K T) ∧
      (∃ T : ℝ, 0 < T ∧ Comparison γ 4 6 L K T) := by
  obtain ⟨W,hW,h⟩ := wave_magnitude hg hk
  have hκ := e.reserve
  refine ⟨min 1 (min (ρ/(W+1)) (1/(2*κ+1))),by positivity,?_⟩
  intro L hL hr'
  simp only [le_min_iff] at hr'
  obtain ⟨h₁,h₂,h₃⟩ := hr'
  have hρ : (W+1)*L ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h₂
  have hc : κ*(L+L) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity)).mp h₃,hL]
  have hb : ∀ X, WholeComparison γ X L K (2*M+8*(D*T)) := e.whole hg (show WaveConstant γ W K from ⟨hW,h⟩) h₁ hρ hc
  have hT : 0 < 2*M+8*(D*T) := by
    have hM := e.factor
    have hD := e.scale
    have hT := e.charge
    positivity
  exact ⟨⟨_,hT,WholeComparison.comparison (hb 1) hg hk le_rfl⟩,⟨_,hT,WholeComparison.comparison (hb 4) hg hk (by norm_num)⟩⟩

end Glass.MixedGrid12

