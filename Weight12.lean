import Project12
import Separation12
import Paper.Sections.CellVisits

/-! Weighted estimates of §9.1. Wave numbers start at one. Explicit
dependencies on the finite number of principal waves occur only in the
stopped-target errors. -/
noncomputable section
open Real Set MeasureTheory
open scoped BigOperators
namespace Glass.Reverse12

variable {N : ℕ} {hN : 0 < N} {z : ℕ → ℝ}
    {σ b A V W y E M K : ℝ}

theorem Schedule.range_bound (hz : Schedule z) (i : ℕ) (hi : 1 ≤ i) : z i ≤ 3 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i 2 with h | h
    · rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · exact hz.first.le
      · rw [hz.second]; norm_num
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨a,c,⟨_,hc,hac,_⟩,_,_,hs⟩ := hz.step n (by omega)
    obtain ⟨j,hj,rfl⟩ := points_mem.mp hc
    linarith [ih (j+1) (by omega) (by omega)]

theorem inverse_squares (n : ℕ) :
    (∑ j ∈ Finset.range n, 1/((j:ℝ)+1)^2) ≤ 2-2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    have h : 1/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1)-2/((n:ℝ)+1+1) := by
      field_simp
      linarith [(Nat.cast_nonneg (α := ℝ) n)]
    linarith

def cap (M E A W : ℝ) (i : ℕ) := E*M*W/((i:ℝ)^2*(M^2+A))

/-- A target is followed only up to its assigned passage. The path
inequality can be obtained from theta_rightward. Y is the array of
principal positions at passage, u the current clipped value of θ. -/
theorem Schedule.target_cap {i : ℕ} {Y : ℕ → ℝ} {u m : ℝ}
    (hz : Schedule z) (hi : 1 ≤ i) (hi' : i ≤ N)
    (hy : -1/8 ≤ y) (hx : Y i = y)
    (hgap : ∀ l, 1 ≤ l → l ≤ N → z l < z i → 16*(z i-z l) ≤ Y i-Y l)
    (hs : 0 < σ) (hb : 0 < b) (ha : 0 ≤ A) (hw : 0 ≤ W) (he : 0 ≤ E)
    (hpath : theta hN z Y y ≤ u)
    (hm : m ≤ E * targetMass b σ A W y z i) :
    (u^8)⁻¹*m ≤ cap (σ*b^3) E A W i := by
  have hp := at_passage (hN := hN) hi hi' hgap
  rw [hx] at hp
  have hu : max (z i-y) 0 ≤ u := by
    apply le_trans _ hpath
    rw [theta,hp]
    exact le_min (max_le (by linarith [hz.range_bound i hi]) (by norm_num))
      (max_le (le_max_right _ _) (le_max_of_le_left (by positivity)))
  have hv : 0 < u := lt_of_lt_of_le (show 0 < theta hN z Y y by
    unfold theta
    exact lt_min (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_left _ _))) hpath
  rw [inv_mul_le_iff₀ (pow_pos hv 8)]
  refine hm.trans ?_
  unfold targetMass cap
  dsimp only
  calc
    _ ≤ E*(σ*b^3*u^8*W / ((i:ℝ)^2*((σ*b^3)^2 + A))) := by
      gcongr

    _ = _ := by ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem sum_caps (W : κ → ℝ) (hW : ∀ i, 0 ≤ W i) (hM : 0 < M)
    (he : 0 ≤ E) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ i, cap M E (∑ k, W k) (W i) (j+1)) ≤ 2*E*M := by
  let S := ∑ k, W k
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => hW i
  have hden : 0 < M^2+S := by positivity
  calc
    _ ≤ ∑ j ∈ Finset.range N, (1/((j:ℝ)+1)^2)*(E*M) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [cap,Nat.cast_add,Nat.cast_one,← Finset.sum_div,← Finset.mul_sum]
      change E*M*S/(((j:ℝ)+1)^2*(M^2+S)) ≤ _
      field_simp
      nlinarith [show 0 ≤ E*M*M^2 by positivity]

    _ ≤ 2*(E*M) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((inverse_squares N).trans (sub_le_self _ (by positivity))) (by positivity)
    _ = _ := by ring

/-- Summation of compensator charges after sharing. λ records the cumulative
charge coefficient from a contact to a label. The column bound is per
contact, so no factor equal to the number of compensators enters. -/
theorem charge_sum (share : ι → κ → ℝ) (credit : κ → ℝ) (hcredit : ∀ r, 0 ≤ credit r)
    (hshare : ∀ r, ∑ l, share l r ≤ K*V) :
    (∑ l, ∑ r, share l r * credit r) ≤ K*V*(∑ r, credit r) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hshare r) (hcredit r)


/-- (9.4) from the per-wave caps and the cumulative charge matrix.
B is an array of weighted suprema, one for each rightward label.
The split between targets and compensators need not use a common indexing. -/
theorem weighted_mass (W : κ → ℝ) (hW : ∀ i, 0 ≤ W i) (hM : 0 < M)
    (he : 0 ≤ E) (N : ℕ) (share : ι → κ → ℝ) (credit : κ → ℝ)
    (hcredit : ∀ r, 0 ≤ credit r) (hshare : ∀ r, ∑ l, share l r ≤ K*V)
    (B target : ι → ℝ)
    (ht : ∑ l, target l ≤ ∑ j ∈ Finset.range N, ∑ i, cap M E (∑ k, W k) (W i) (j+1))
    (h : ∀ l, B l ≤ target l + ∑ r, share l r * credit r) :
    ∑ l, B l ≤ 2*E*M + K*V*(∑ r, credit r) := by
  refine (Finset.sum_le_sum (fun l _ => h l)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (ht.trans (sum_caps W hW hM he N)) (charge_sum share credit hcredit hshare)

/-- Weighted pointwise consequence of (7.12) and (7.13). Here u is Λ,
g the group mass, d the principal mass, c the entropy column, ρ the
density product, and T an upper bound on Λ times the group mass. -/
theorem weighted_row {γ u g d c ρ f v e T : ℝ}
    (hg : 1 < γ) (hv : 0 ≤ V) (hs : 2*V ≤ 1/2) (_hk : 0 ≤ K)
    (hu : 0 ≤ u) (he : 0 ≤ e) (_hp : 0 ≤ ρ) (hT : 0 ≤ T)
    (hgroup : g ∈ Icc 0 (2*V)) (hprincipal : d ∈ Icc 0 (2*V))
    (hc : c ≤ 4*shockCoeff γ*g^2) (hweight : u*g ≤ T)
    (hf : f ∈ Icc 0 (K*ρ)) (hy : v = c*f + e*deriv (jump γ) d*f) :
    u*v ≤ (8*shockCoeff γ*K)*(V*T*ρ + V^2*(u*e*ρ)) := by
  have hγ := shockCoeff_pos hg
  have hc' : u*c ≤ 8*shockCoeff γ*V*T := by
    calc
      _ ≤ u*(4*shockCoeff γ*g^2) := mul_le_mul_of_nonneg_left hc hu
      _ = 4*shockCoeff γ*g*(u*g) := by ring
      _ ≤ 4*shockCoeff γ*(2*V)*T := by
        have := hgroup.1
        gcongr
        exact hgroup.2
      _ = _ := by ring
  have hd : deriv (jump γ) d ≤ 8*shockCoeff γ*V^2 := by
    refine (jump_deriv_bounds hg hprincipal.1 (hprincipal.2.trans hs)).2.trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprincipal.1 hprincipal.2 2)
      (show 0 ≤ 2*shockCoeff γ by positivity)).trans_eq ?_
    ring
  rw [hy]
  calc
    _ = u*c*f + u*e*(deriv (jump γ) d*f) := by ring
    _ ≤ (8*shockCoeff γ*V*T)*(K*ρ) + u*e*((8*shockCoeff γ*V^2)*(K*ρ)) :=
      add_le_add (mul_le_mul hc' hf.2 hf.1 (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul hd hf.2 hf.1 (by positivity)) (by positivity))
    _ = _ := by ring

/-- Integration on the product of space, time and pair indices.
The first budget is on all acoustic crossings. The second involves only
the designated ones, with their weight, before stopping. -/
theorem integrated_birth {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {γ T B : ℝ} {u g d c ρ f v e : α → ℝ}
    (hg : 1 < γ) (hv : 0 ≤ V) (hs : 2*V ≤ 1/2) (hk : 0 ≤ K) (hT : 0 ≤ T)
    (hrows : ∀ᵐ x ∂μ, 0 ≤ u x ∧ 0 ≤ e x ∧ 0 ≤ ρ x ∧
      g x ∈ Icc 0 (2*V) ∧ d x ∈ Icc 0 (2*V) ∧ c x ≤ 4*shockCoeff γ*(g x)^2 ∧
      u x * g x ≤ T ∧ f x ∈ Icc 0 (K*ρ x) ∧
      v x = c x*f x + e x*deriv (jump γ) (d x)*f x)
    (hi : Integrable ρ μ) (hj : Integrable (fun x => u x*e x*ρ x) μ)
    (hy : Integrable (fun x => u x*v x) μ)
    (hcross : (∫ x, ρ x ∂μ) ≤ B*V^2)
    (hassign : (∫ x, u x*e x*ρ x ∂μ) ≤ B*V*M) :
    (∫ x, u x*v x ∂μ) ≤ (8*shockCoeff γ*K*B)*V^3*(T+M) := by
  have hγ := shockCoeff_pos hg
  have hm := ((hi.const_mul (V*T)).add (hj.const_mul (V^2))).const_mul (8*shockCoeff γ*K)
  refine (integral_mono_ae hy hm ?_).trans ?_
  · filter_upwards [hrows] with x hx
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hx
    exact weighted_row hg hv hs hk h1 h2 h3 hT h4 h5 h6 h7 h8 h9
  · rw [integral_const_mul,integral_add' (hi.const_mul (V*T)) (hj.const_mul (V^2)),
        integral_const_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hcross (by positivity : 0 ≤ V*T))
      (mul_le_mul_of_nonneg_left hassign (sq_nonneg V)))
      (by positivity : 0 ≤ 8*shockCoeff γ*K)).trans_eq (by ring)


/-- Absorption with the two independently obtained estimates. No relation
between the contact weight A and M is assumed in advance. -/
theorem absorb {P R B T ε : ℝ}
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hK : 0 ≤ K) (hR : 0 ≤ R) (_hE : 0 ≤ E)
    (hA : 0 ≤ A) (he : ε ≤ M)
    (hm : B ≤ 2*E*M + K*V*A)
    (hg : T ≤ P*B + ε) (hp : 0 ≤ P)
    (ha : A ≤ R*V^3*(T+M)) (hsmall : R*P*K*V^4 ≤ 1/2)
    (hsmall' : 2*R*(2*P*E+2)*K*V^4 ≤ 1) :
    A ≤ 2*R*(2*P*E+2)*V^3*M ∧ B ≤ (2*E+1)*M := by
  have hab : A ≤ 2*R*(2*P*E+2)*V^3*M := by
    have h1 : T+M ≤ P*(2*E*M+K*V*A)+M+M := by
      linarith only [he,hg,mul_le_mul_of_nonneg_left hm hp]
    have h2 := ha.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    linarith only [h2,mul_le_mul_of_nonneg_right hsmall hA]
  -- The B coefficient also has to absorb the factor 2*P*E+2.
  refine ⟨hab,?_⟩
  have haux : K*V*A ≤ M := by
    have hp' := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ K*V)
    linarith only [hp', mul_le_mul_of_nonneg_right hsmall' hM]
  linarith

section Pairs
open Classical
variable {B U : ι → ℝ} {bad : ι → Finset ι} {δ L : ℝ}

/-- One exception in a row for each stopped principal wave. -/
def penalty (bad : ι → Finset ι) (U : ι → ℝ) (δ : ℝ) (l m : ι) : ℝ :=
  if m ∈ bad l then U l*δ else 0

theorem penalty_sum (hU : ∀ l, 0 ≤ U l) (hd : 0 ≤ δ)
    (hbad : ∀ l, (bad l).card ≤ N) :
    (∑ l, ∑ m, penalty bad U δ l m) ≤ (N:ℝ)*δ*∑ l, U l := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [penalty,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul]
  have hn : ((bad l).card:ℝ) ≤ N := by exact_mod_cast hbad l
  exact (mul_le_mul_of_nonneg_right hn (mul_nonneg (hU l) hd)).trans_eq (by ring)

def envelope (bad : ι → Finset ι) (B U : ι → ℝ) (δ L : ℝ) (l m : ι) : ℝ :=
  B l * B m + L^2*(penalty bad U δ l m + penalty bad U δ m l)

theorem envelope_sum (B : ι → ℝ) (L : ℝ) (hU : ∀ l, 0 ≤ U l) (hd : 0 ≤ δ)
    (hbad : ∀ l, (bad l).card ≤ N) :
    (∑ l, ∑ m, envelope bad B U δ L l m) ≤
      (∑ l, B l)^2 + 2*L^2*N*δ*(∑ l, U l) := by
  have h := penalty_sum hU hd hbad
  simp only [envelope,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  have he : (∑ l, ∑ m, penalty bad U δ m l) = ∑ m, ∑ l, penalty bad U δ m l := Finset.sum_comm
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg L)]

omit [Fintype ι] in theorem pair_envelope {u x y : ℝ} {l m : ι} (hB : ∀ l, 0 ≤ B l)
    (hU : ∀ l, 0 ≤ U l) (hd : 0 ≤ δ) (hu : u ∈ Icc 0 L)
    (hx : x ∈ Icc 0 (U l)) (hy : y ∈ Icc 0 (U m))
    (hl : u*x ≤ B l ∨ l ∈ bad m ∧ x ≤ δ)
    (hm : u*y ≤ B m ∨ m ∈ bad l ∧ y ≤ δ) :
    u^2*x*y ≤ envelope bad B U δ L l m := by
  have nonneg (i j) : 0 ≤ penalty bad U δ i j := by
    unfold penalty
    split
    · exact mul_nonneg (hU _) hd
    exact le_rfl
  have hprod := mul_nonneg (hB l) (hB m)
  have hs : u^2 ≤ L^2 := pow_le_pow_left₀ hu.1 hu.2 2
  unfold envelope
  rcases hl with hl | ⟨hbad,hx'⟩
  · rcases hm with hm | ⟨hbad,hy'⟩
    · refine le_trans ?_ (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg L) (add_nonneg (nonneg l m) (nonneg m l))))
      exact (show u^2*x*y = u*x*(u*y) by ring).le.trans
        (mul_le_mul hl hm (mul_nonneg hu.1 hy.1) (hB _))
    · refine le_trans ?_ (le_add_of_nonneg_left hprod)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (nonneg m l)) (sq_nonneg L))
      rw [penalty,ite_eq_left hbad,mul_assoc]
      exact mul_le_mul hs (mul_le_mul hx.2 hy' hy.1 (hU _)) (mul_nonneg hx.1 hy.1) (sq_nonneg L)
  · refine le_trans ?_ (le_add_of_nonneg_left hprod)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nonneg l m)) (sq_nonneg L))
    rw [penalty,ite_eq_left hbad,mul_assoc,mul_comm x y]
    exact mul_le_mul hs (mul_le_mul hy.2 hx' hx.1 (hU _)) (mul_nonneg hy.1 hx.1) (sq_nonneg L)
end Pairs


section Grid
open Classical
variable {ω H : ℝ} {H₀ φ : ℝ → ℝ}

def kernel (H₀ φ : ℝ → ℝ) (ω gap : ℝ) (X : ℝ → ℝ) (y t : ℝ) :=
  |deriv (cutWeight H₀ ω gap) t| * φ ((X t-y)/ω)

/-- Disjoint pair visits are counted via the actual time derivative
of (7.5). Every cell may use its own maximizing time. -/
theorem sum_visits (hc : IsCutProfile H₀) (hf : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type*} [Fintype ι] [Fintype κ], ∀ ω H : ℝ, 0 < ω → ω ≤ 1 →
      ∀ y t : κ → ℝ, (∀ i j, i ≠ j → ω ≤ |y i-y j|) → (∀ i, t i ∈ Icc 0 H) →
      ∀ X : ι → ℝ → ℝ, (∀ l, LipschitzOnWith 2 (X l) (Icc 0 H)) →
      ∀ gap cost : ι → ι → ℝ, (∀ l m, 0 ≤ cost l m) →
      (∑ i, ω * ∑ l, ∑ m, cost l m * kernel H₀ φ ω (gap l m) (X l) (y i) (t i)) ≤
        C*(∑ l, ∑ m, cost l m) := by
  obtain ⟨C,hC,h⟩ := cell_pair_bound hc hf
  refine ⟨C,hC,?_⟩
  intro ι κ _ _ ω H hw hw' y t hy ht X hx gap cost hn
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  have he := h ω hw hw' H (gap l m) y hy (X l) (hx l) (cost l m) 1 (hn l m) one_pos.le
    (fun _ => cost l m) (fun _ => 1) (fun _ _ => ⟨hn l m,le_rfl⟩)
    (fun _ _ => ⟨one_pos.le,le_rfl⟩) (fun i => {t i}) (fun i => singleton_nonempty _)
    (fun i => singleton_subset_iff.mpr (ht i))
  simpa only [Set.image_singleton,csSup_singleton,mul_one,kernel,mul_assoc] using he

/-- The weighted update in (9.3). For the nonnegative summands it suffices
to majorize the unordered pairs by the full double sum. The exceptional
target in each row need not be the same for different rows. -/
theorem weight_grid (hc : IsCutProfile H₀) (hf : IsLeafKernel φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type*} [Fintype ι] [Fintype κ], ∀ ω H : ℝ, 0 < ω → ω ≤ 1 →
      ∀ y t : κ → ℝ, (∀ i j, i ≠ j → ω ≤ |y i-y j|) → (∀ i, t i ∈ Icc 0 H) →
      ∀ X : ι → ℝ → ℝ, (∀ l, LipschitzOnWith 2 (X l) (Icc 0 H)) →
      ∀ (gap : ι → ι → ℝ) (bad : ι → Finset ι) (N : ℕ) (B U : ι → ℝ) (δ L : ℝ),
      (∀ l, 0 ≤ B l) → (∀ l, 0 ≤ U l) → 0 ≤ δ → (∀ l, (bad l).card ≤ N) →
      ∀ (W W₀ u : κ → ℝ) (M : ι → ℝ → ℝ),
      (∀ i, u i ∈ Icc 0 L) → (∀ i l, M l (t i) ∈ Icc 0 (U l)) →
      (∀ i l m, kernel H₀ φ ω (gap l m) (X l) (y i) (t i) ≠ 0 →
        (u i*M l (t i) ≤ B l ∨ l ∈ bad m ∧ M l (t i) ≤ δ) ∧
        (u i*M m (t i) ≤ B m ∨ m ∈ bad l ∧ M m (t i) ≤ δ)) →
      (∀ i, W i ≤ W₀ i + ω * ∑ l, ∑ m, (u i)^2*M l (t i)*M m (t i)*
        kernel H₀ φ ω (gap l m) (X l) (y i) (t i)) →
      ∑ i, W i ≤ ∑ i, W₀ i + C*((∑ l, B l)^2 + 2*L^2*N*δ*(∑ l, U l)) := by
  obtain ⟨C,hC,h⟩ := sum_visits hc hf
  refine ⟨C,hC,?_⟩
  intro ι κ _ _ ω H hw hw' y t hy ht X hx gap bad N B U δ L hB hU hd hbad W W₀ u M hu hm hex hW
  have hn (l m) : 0 ≤ envelope bad B U δ L l m := by
    have hp (i j) : 0 ≤ penalty bad U δ i j := by
      unfold penalty
      split
      · exact mul_nonneg (hU _) hd
      exact le_rfl
    exact add_nonneg (mul_nonneg (hB l) (hB m))
      (mul_nonneg (sq_nonneg _) (add_nonneg (hp l m) (hp m l)))
  refine (Finset.sum_le_sum (fun i _ => hW i)).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add le_rfl
  refine le_trans ?_ ((h ω H hw hw' y t hy ht X hx gap _ hn).trans
    (mul_le_mul_of_nonneg_left (envelope_sum B L hU hd hbad) hC.le))
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ hw.le
  apply Finset.sum_le_sum
  intro l _
  apply Finset.sum_le_sum
  intro m _
  by_cases h0 : kernel H₀ φ ω (gap l m) (X l) (y i) (t i) = 0
  · rw [h0,mul_zero,mul_zero]
  obtain ⟨hl,hr⟩ := hex i l m h0
  exact mul_le_mul_of_nonneg_right (pair_envelope hB hU hd (hu i) (hm i l) (hm i m) hl hr)
    (mul_nonneg (abs_nonneg _) (hf.nonneg _))
end Grid


theorem theta_weight {Y : ℕ → ℝ} (hN : 0 < N) (z : ℕ → ℝ) (x : ℝ) :
    ((theta hN z Y x)^8)⁻¹ ∈ Icc 0 ((N:ℝ)^8) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hl : 1/(N:ℝ) ≤ theta hN z Y x :=
    le_min ((div_le_iff₀ hp).mpr (by linarith)) (le_max_left _ _)
  have ht : 0 < theta hN z Y x := lt_of_lt_of_le (by positivity) hl
  rw [← inv_pow]
  refine ⟨by positivity,pow_le_pow_left₀ (by positivity) ?_ 8⟩
  rw [← one_div,div_le_iff₀ ht,mul_comm]
  exact (div_le_iff₀ hp).mp hl

/-- On a single group the exception costs L*N*δ, without a factor
equal to the total number of labels. -/
theorem group_budget (I S : Finset ι) (B m : ι → ℝ) {u L δ : ℝ}
    (hB : ∀ i, 0 ≤ B i) (hu : u ∈ Icc 0 L) (hd : 0 ≤ δ)
    (hS : S.card ≤ N) (he : ∀ i ∈ I, u*m i ≤ B i ∨ i ∈ S ∧ m i ≤ δ) :
    u*(∑ i ∈ I, m i) ≤ (∑ i, B i) + L*N*δ := by
  classical
  have hL := hu.1.trans hu.2
  let q := fun i => if i ∈ S then L*δ else 0
  have hq (i) : 0 ≤ q i := by unfold q; split <;> positivity
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ I, (B i+q i) := by
      apply Finset.sum_le_sum
      intro i hi
      rcases he i hi with h | ⟨h,hh⟩
      · exact h.trans (le_add_of_nonneg_right (hq i))
      · have hqi : q i = L*δ := ite_eq_left h
        rw [hqi]
        exact (mul_le_mul_of_nonneg_left hh hu.1).trans
          ((mul_le_mul_of_nonneg_right hu.2 hd).trans (le_add_of_nonneg_left (hB i)))
    _ ≤ ∑ i, (B i+q i) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => add_nonneg (hB i) (hq i))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply add_le_add le_rfl
      simp only [q,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
        Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hS : (S.card:ℝ) ≤ N)
        (mul_nonneg hL hd)).trans_eq (by ring)

/-- Direct substitution of the integrated contact bound and the grid sum.
The two mesh errors are quantified separately, for fixed N. J is the
uniform constant returned by weight_grid, R the coefficient of integrated_birth. -/
theorem close_weights {J R C₀ L δ : ℝ}
    (W W₀ : κ → ℝ) (share : ι → κ → ℝ) (credit : κ → ℝ)
    (B U target : ι → ℝ) (hW : ∀ i, 0 ≤ W i) (hcredit : ∀ r, 0 ≤ credit r)
    (hB : ∀ l, 0 ≤ B l) (hM : 0 < M) (he : 0 ≤ E)
    (hv : 0 ≤ V) (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J)
    (hshare : ∀ r, ∑ l, share l r ≤ K*V)
    (ht : ∑ l, target l ≤ ∑ j ∈ Finset.range N, ∑ i, cap M E (∑ k, W k) (W i) (j+1))
    (h : ∀ l, B l ≤ target l + ∑ r, share l r * credit r)
    (ha : ∑ r, credit r ≤ R*V^3*((∑ l, B l)+L*N*δ+M))
    (hgrid : ∑ i, W i ≤ (∑ i, W₀ i) + J*((∑ l, B l)^2 + 2*L^2*N*δ*(∑ l, U l)))
    (hbase : ∑ i, W₀ i ≤ C₀*M^2)
    (hmesh₁ : L*N*δ ≤ M) (hmesh₂ : 2*L^2*N*δ*(∑ l, U l) ≤ M^2)
    (hsmall : R*K*V^4 ≤ 1/2) (hsmall' : 2*R*(2*E+2)*K*V^4 ≤ 1) :
    (∑ r, credit r) ≤ 2*R*(2*E+2)*V^3*M ∧
    (∑ l, B l) ≤ (2*E+1)*M ∧
    (∑ i, W i) ≤ (C₀+J*((2*E+1)^2+1))*M^2 := by
  have hmass := weighted_mass W hW hM he N share credit hcredit hshare B target ht h
  obtain ⟨h₁,h₂⟩ := absorb (P := 1) hv hM.le hK hR he
    (Finset.sum_nonneg fun r _ => hcredit r) hmesh₁ hmass
    (T := (∑ l, B l)+L*N*δ) (by simp) one_pos.le ha
    (by simpa using hsmall) (by simpa using hsmall')
  refine ⟨by simpa using h₁,h₂,hgrid.trans ?_⟩
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun l _ => hB l) h₂ 2
  exact (add_le_add hbase (mul_le_mul_of_nonneg_left (add_le_add hsq hmesh₂) hJ)).trans_eq (by ring)

/-- Transfer the closed budget to the actual projection theorem. -/
theorem projection_bounds {W : κ → ℝ} {ω C₀ J L a : ℝ}
    (hw : 0 < ω) (hb : 0 < b) (hs : 0 < σ) (hW : ∀ i, 0 ≤ W i)
    (hC : 0 ≤ C₀) (hJ : 0 ≤ J) (hk : 0 ≤ K)
    (hbudget : ∑ i, W i ≤ (C₀+J*((2*E+1)^2+1))*(σ*b^3)^2)
    (hsmall : (K*800^8*((1+(C₀+J*((2*E+1)^2+1)))*L))*σ ≤ a/2) :
    Bounds b σ (∑ i, W i) (C₀+J*((2*E+1)^2+1)) K L a ω :=
  ⟨hw,hb,hs,Finset.sum_nonneg fun i _ => hW i,by positivity,hk,hbudget,hsmall⟩

end Glass.Reverse12
#print axioms Glass.Reverse12.Schedule.target_cap
#print axioms Glass.Reverse12.weighted_mass
#print axioms Glass.Reverse12.integrated_birth
#print axioms Glass.Reverse12.weight_grid
#print axioms Glass.Reverse12.close_weights

