import Mass12
import Fixed12
import Paper.Sections.EntropyPrimitive
import Paper.Sections.StationarySlice
import Paper.Sections.MeshStationary

/-! (9.5)–(9.6) to (6.6). The mesh after coalescing the integer
factors n+1 and k has 10*((n+1)*k) cells. The number of principal
waves N is independent of the number n+1 of coarse cells.
We require the local assigned flights, the closed weight and weighted
birth budgets, and the final stationary matrix equation. Existence
of a fixed point with these properties is not assumed as a theorem. -/
noncomputable section
open Real MeasureTheory Set
open scoped Matrix.Norms.Operator ContDiff
namespace Glass.Reverse12
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {N k : ℕ} {γ h a K H δ b σ A w y C J : ℝ}
    {Z : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}

def weightedBirth (hN : 0 < N) (Z : ℕ → ℝ) (P : ℕ → ℝ → ℝ)
    (y H : ℝ) (B : ℝ → ℝ) :=
  ∫ s in (0:ℝ)..H, ((theta hN Z (fun i => P i s) y)^8)⁻¹ * B s

section Single
variable {m R B : ℝ → ℝ} (e : CellRun γ h a K H δ b σ A w y N Z P φ m R B)

include e in
theorem CellRun.mass_compare (h₀ : m 0 = 0) :
    0 ≤ m H ∧ m H ≤ exp K * 4^8 * weightedBirth e.count Z P y H B := by
  have hh : 0 ≤ H := by linarith [e.horizon]
  let f (s : ℝ) := theta e.count Z (fun i => P i s) y
  have hf (s : ℝ) : 0 < f s := e.width.trans_le
    (le_min (by linarith [e.narrow]) (e.mesh.trans (le_max_left _ _)))
  have hcont : ContinuousOn f (Icc 0 H) := by
    unfold f theta raw
    refine continuousOn_const.inf (continuousOn_const.sup ?_)
    refine ContinuousOn.finset_inf'_apply
      (f := fun j s => candidate Z (fun i => P i s) y (j+1)) _ ?_
    intro j hj
    obtain ⟨_,_,_,hrow,_,_⟩ := e.assignments (j+1) (by omega)
      (by have := Finset.mem_range.mp hj; omega)
    obtain ⟨_,hl⟩ := hrow.flight.yl
    unfold candidate
    exact (continuousOn_const.add
      (((continuousOn_const.sub hl.continuousOn).sup continuousOn_const).div_const 8)).sub
        continuousOn_const
  have hweight : ContinuousOn (fun s => ((f s)^8)⁻¹) (uIcc 0 H) := by
    rw [uIcc_of_le hh]
    exact (hcont.pow 8).inv₀ fun s _ => (pow_pos (hf s) 8).ne'
  have hc := e.contact
  have ht := birth_factor hh hc.mass hc.start hc.rate hc.births hc.sign hc.ode hc.bound
  have hn := intervalIntegral.integral_nonneg_of_ae_restrict hh hc.sign
  refine ⟨(mul_nonneg (exp_pos _).le (add_nonneg hc.start hn)).trans ht.1,ht.2.trans ?_⟩
  rw [h₀,zero_add,mul_assoc,weightedBirth]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos K).le
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_ae_restrict hh hc.births
    ((hc.births.continuousOn_mul hweight).const_mul _)
  filter_upwards [hc.sign] with s hs
  have hle : (f s)^8 ≤ 4^8 := pow_le_pow_left₀ (hf s).le (min_le_left _ _) _
  have hw : 1 ≤ (4:ℝ)^8 * ((f s)^8)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (hf s) 8),one_mul]
    exact hle
  rw [← mul_assoc]
  exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hw hs)

end Single

/-- Common grid data at a fixed point. J is the coefficient of V³M
in the first conclusion of close_weights, with V=4b and M=σb³. -/
structure ContactGrid (γ h a K H b σ C J : ℝ) (N k : ℕ)
    (Z : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (W W₀ : Fin (10*k) → ℝ) (m R B : Fin (10*k) → ℝ → ℝ) : Prop where
  fine : 2 ≤ k
  count : 0 < N
  small : (1+C)*σ*(amountCoeff γ h a K)⁻¹ ≤ 1
  bpos : 0 < b
  spos : 0 < σ
  cpos : 0 ≤ C
  base : ∀ i, W₀ i ≤ W i
  nonneg : ∀ i, 0 ≤ W i
  weights : ∑ i, W i ≤ C*(σ*b^3)^2
  initial : ∀ i, m i 0 = 0
  births : (∑ i, weightedBirth count Z P (meshCenter k i) H (B i)) ≤ J*(4*b)^3*(σ*b^3)
  runs : ∀ i, CellRun γ h a K H (meshWidth 0 k) b σ (∑ j, W j) (W i)
    (meshCenter k i) N Z P φ (m i) (R i) (B i)

def dropCoeff (K J σ : ℝ) := exp K * 4^8 * J * 4^3 * σ

variable {W W₀ : Fin (10*k) → ℝ} {m R B : Fin (10*k) → ℝ → ℝ}
    (g : ContactGrid γ h a K H b σ C J N k Z P φ W W₀ m R B)

include g in
theorem ContactGrid.total :
    (∀ i, 0 ≤ m i H) ∧ (∑ i, m i H) ≤ dropCoeff K J σ*b^6 := by
  have hc (i) := (g.runs i).mass_compare (g.initial i)
  refine ⟨fun i => (hc i).1,?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hc i).2).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left g.births (by positivity)).trans_eq
    (by unfold dropCoeff; ring)

/- The (6.6) estimate holds also at shared cell endpoints, separately
for each incident cell. The variation identity concerns the entire line. -/
include g in
theorem ContactGrid.primitive (s : ℝ) :
    let Q := meshStationary k φ (fun i => m i H)
    let S := entropyPrimitive s Q
    ContDiff ℝ ∞ S ∧ Antitone S ∧
    (∀ x ≤ -1/4, S x = S (-1/4)) ∧ (∀ x ≥ 5/4, S x = S (5/4)) ∧
    (∀ x, HasDerivAt S (-Q x) x) ∧
    eVariationOn S univ = ENNReal.ofReal (∑ i, m i H) ∧
    eVariationOn S univ ≤ ENNReal.ofReal (dropCoeff K J σ*b^6) ∧
    ∀ i : Fin (10*k), ∀ x ∈ meshCell 0 k i.val,
      W₀ i / meshWidth 0 k ≤ -deriv S x := by
  have hk := g.fine
  have hφ := (g.runs ⟨0,by omega⟩).shape
  obtain ⟨hp,ht⟩ := g.total
  obtain ⟨hc,hn,hs,_,he⟩ := meshStationary_spec (m := fun i => m i H) hφ hk hp
  have hsp := subset_closure.trans hs
  obtain ⟨hd,ha,hl,hr,hq,hv⟩ := entropy_primitive s hc hn hsp (he.trans_le ht)
  refine ⟨hd,ha,hl,hr,entropyPrimitive_deriv s hc.continuous,
    (entropyPrimitive_variation s hc.continuous hn hsp).trans (congrArg ENNReal.ofReal he),hv,?_⟩
  intro i x hx
  rw [hq]
  exact (g.runs i).terminal_sum (meshCenter k) (fun j => m j H) i rfl rfl hp
    ((meshCenter_half k i).mp hx) (g.nonneg i) (g.base i) g.bpos g.spos
    (Finset.sum_nonneg fun j _ => g.nonneg j) g.cpos g.weights g.small

variable {U : Profile} {L : ℝ → GasMatrix}

include g in
theorem ContactGrid.endpoint (hp : ∀ x ∈ Ioo 0 1, Physical γ (U x))
    (hz : ∀ x ∈ Ioo 0 1, L x = stateMatrix γ (U x))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt L (L x *
      (meshStationary k φ (fun i => m i H) x • gasGenerator γ 0 (-1) 0)) x) :
    ∃ q v : ℝ, ∃ S : ℝ → ℝ,
      (∀ x ∈ Ioo 0 1, U x = gasState γ q v (S x)) ∧
      ContDiff ℝ ∞ S ∧ Antitone S ∧
      (∀ x ≤ -1/4, S x = S (-1/4)) ∧ (∀ x ≥ 5/4, S x = S (5/4)) ∧
      eVariationOn S univ ≤ ENNReal.ofReal (dropCoeff K J σ*b^6) ∧
      ∀ i : Fin (10*k), ∀ x ∈ meshCell 0 k i.val,
        W₀ i / meshWidth 0 k ≤ -deriv S x := by
  let Q := meshStationary k φ (fun i => m i H)
  let s := entropy γ (U (1/2)) + ∫ t in (0:ℝ)..1/2, Q t
  have hval : entropy γ (U (1/2)) = entropyPrimitive s Q (1/2) := by
    simp [entropyPrimitive,s]
  obtain ⟨hc,ha,hl,hr,hder,_,hv,hcell⟩ := g.primitive s
  have hg := (g.runs ⟨0,by have := g.fine; omega⟩).gas
  obtain ⟨q,v,h⟩ := stationary_slice_anchor hg hp hz hd (by norm_num : (1/2:ℝ) ∈ Ioo 0 1)
    hval (fun x _ => hder x)
  exact ⟨q,v,_,h,hc,ha,hl,hr,hv,hcell⟩

variable {n p : ℕ} {c D : ℝ} {E : Type*} [NormedAddCommGroup E]
    {u : Fin (n+1) → E}

/- The exact reverse input of Fixed12.match_grid, with samples of the
actual physical entropy, including the reindexing of the closed cells. -/
include g in
theorem ContactGrid.match_input (hn : 0 < n) (hsize : k = (n+1)*p)
    (hw : ∀ r : Fin (10*(n+1)*p),
      W₀ (r.cast (by rw [hsize,Nat.mul_assoc])) = meshWeights p c b (meanJumps u) r)
    (hD : dropCoeff K J σ ≤ D)
    (hp : ∀ x ∈ Ioo 0 1, Physical γ (U x))
    (hz : ∀ x ∈ Ioo 0 1, L x = stateMatrix γ (U x))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt L (L x *
      (meshStationary k φ (fun i => m i H) x • gasGenerator γ 0 (-1) 0)) x) :
    ∃ S : ℝ → ℝ, midSamples n (fun x => entropy γ (U x)) = midSamples n S ∧
      Differentiable ℝ S ∧ Antitone S ∧ eVariationOn S univ ≤ ENNReal.ofReal (D*b^6) ∧
      ∀ r : Fin (10*(n+1)*p), ∀ x ∈ meshCell n p r.val, x ∈ Ioo 0 1 →
        meshWeights p c b (meanJumps u) r / meshWidth n p ≤ -deriv S x := by
  obtain ⟨q,v,S,he,hc,ha,_,_,hv,hcell⟩ := g.endpoint hp hz hd
  have hg := (g.runs ⟨0,by have := g.fine; omega⟩).gas
  refine ⟨S,?_,hc.differentiable (by simp),ha,
    hv.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD (by positivity))),?_⟩
  · funext i
    unfold midSamples midMean
    apply congrArg (fun v : ℝ => (2*((n+1:ℕ):ℝ)) • v)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change entropy γ (U x) = S x
    rw [he x (midCell_subset (by omega : 2 ≤ n+1) i.isLt hx),gasState_entropy hg]
  · intro r x hx _
    have hδ : meshWidth 0 k = meshWidth n p := by
      rw [hsize]
      unfold meshWidth
      push_cast
      ring
    have hx' : x ∈ meshCell 0 k r.val := by
      simpa only [meshCell,meshEdge,hδ] using hx
    have hh := hcell (r.cast (by rw [hsize,Nat.mul_assoc])) x hx'
    rwa [hw r,hδ] at hh

/- The pre-matching inequality of (6.8) directly for the entropy
averages of the physical profile, before the common additive shift. -/
include g in
theorem ContactGrid.sample_drop (hn : 0 < n) (hsize : k = (n+1)*p)
    (hw : ∀ r : Fin (10*(n+1)*p),
      W₀ (r.cast (by rw [hsize,Nat.mul_assoc])) = meshWeights p c b (meanJumps u) r)
    (hp : ∀ x ∈ Ioo 0 1, Physical γ (U x))
    (hz : ∀ x ∈ Ioo 0 1, L x = stateMatrix γ (U x))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt L (L x *
      (meshStationary k φ (fun i => m i H) x • gasGenerator γ 0 (-1) 0)) x)
    (i : Fin n) :
    ‖meanJumps u i‖ / (c*b) ≤
      -adjacent (midSamples n (fun x => entropy γ (U x))) i := by
  obtain ⟨S,he,hS,ha,_,hs⟩ := g.match_input hn hsize hw le_rfl hp hz hd
  have hf : 0 < p := Nat.pos_of_ne_zero (by
    intro h0
    have hk := g.fine
    rw [h0,mul_zero] at hsize
    omega)
  rw [he]
  exact Fixed12.gap_drop hn hf hS ha hs i

end Glass.Reverse12

#print axioms Glass.Reverse12.CellRun.mass_compare
#print axioms Glass.Reverse12.ContactGrid.primitive
#print axioms Glass.Reverse12.ContactGrid.endpoint
#print axioms Glass.Reverse12.ContactGrid.match_input

#print axioms Glass.Reverse12.ContactGrid.sample_drop

