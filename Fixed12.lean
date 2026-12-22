import Paper.Sections.Joint
import Paper.Sections.TraceMesh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination

/-!
§6 of the 12-page manuscript. The trial variables besides the signed
strengths may include continuous paths in an infinite dimensional space.
We prove Schauder for a compact convex set from the finite simplex case
of Brouwer. No continuous choice of reverse fixed points is necessary.
-/
noncomputable section
open Set Metric Real
namespace Glass.Fixed12

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}

private def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

private theorem simplex_convex (ι : Type*) [Fintype ι] : Convex ℝ (simplex ι) := by
  refine fun f hf g hg a b ha hb hab => ⟨fun i =>
    add_nonneg (mul_nonneg ha (hf.1 i)) (mul_nonneg hb (hg.1 i)), ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,hf.2,hg.2,mul_one,hab]

private theorem simplex_compact (ι : Type*) [Fintype ι] : IsCompact (simplex ι) := by
  refine isCompact_Icc.of_isClosed_subset (s := Icc (0 : ι → ℝ) 1) ?_ ?_
  · change IsClosed ({t : ι → ℝ | 0 ≤ t} ∩ {t | ∑ i, t i = 1})
    exact isClosed_Ici.inter (isClosed_eq (continuous_finsetSum _ (fun i _ =>
      continuous_apply i)) continuous_const)
  intro f hf
  exact ⟨hf.1,fun i => (Finset.single_le_sum (fun j _ => hf.1 j)
    (Finset.mem_univ i)).trans_eq hf.2⟩
/-- Finite cover with barycentric weights supported in the ε-balls. -/
private theorem simplex_approx (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (f : K → K) (hf : Continuous f) :
    ∃ x, dist (f x) x ≤ ε := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x : K => ball x ε)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self hε⟩)
  let w : K → s → ℝ := fun x i => max (ε - dist x i.val) 0
  have hw (i : s) : Continuous (fun x => w x i) :=
    (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const
  have hnw (x : K) (i : s) : 0 ≤ w x i := le_max_right _ _
  let W := fun x : K => ∑ i : s, w x i
  have hp (x : K) : 0 < W x := by
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact Finset.sum_pos' (fun i _ => hnw x i)
      ⟨⟨y,hy⟩,Finset.mem_univ _,(sub_pos.mpr (mem_ball.mp hyx)).trans_le (le_max_left _ _)⟩
  have hW : Continuous W := continuous_finsetSum _ (fun i _ => hw i)
  let P : K → simplex s := fun x =>
    ⟨fun i => w x i / W x, fun i => div_nonneg (hnw x i) (hp x).le,
      by rw [← Finset.sum_div]; exact div_self (hp x).ne'⟩
  have hP : Continuous P :=
    (continuous_pi (fun i => (hw i).div hW (fun x => (hp x).ne'))).subtype_mk _
  let A : simplex s → K := fun t =>
    ⟨∑ i : s, t.val i • i.val.val,
      hv.sum_mem (fun i _ => t.property.1 i) t.property.2 (fun i _ => i.val.property)⟩
  have hA : Continuous A := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  obtain ⟨z,hz⟩ := hn
  obtain ⟨t,ht⟩ := brouwer (simplex_compact s) (simplex_convex s)
    ⟨_,(P ⟨z,hz⟩).property⟩ (P ∘ f ∘ A) (hP.comp (hf.comp hA))
  let y := f (A t)
  have hty : P y = t := ht
  refine ⟨A t,?_⟩
  change dist y (A t) ≤ ε
  conv_lhs => rhs; rw [← hty]
  change dist y.val (∑ i : s, (P y).val i • i.val.val) ≤ ε
  have hsum := (P y).property.2
  rw [dist_eq_norm,show y.val - (∑ i : s, (P y).val i • i.val.val) =
        ∑ i : s, (P y).val i • (y.val - i.val.val) by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul]]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : s, (P y).val i * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,Real.norm_of_nonneg ((P y).property.1 i),← dist_eq_norm]
      by_cases hi : dist y i.val ≤ ε
      · exact mul_le_mul_of_nonneg_left hi ((P y).property.1 i)
      have he : (P y).val i = 0 := by
        simp [P,w,max_eq_right (sub_nonpos.mpr (le_of_not_ge hi))]
      rw [he,zero_mul,zero_mul]
    _ = ε := by rw [← Finset.sum_mul,hsum,one_mul]

/-- Schauder on compact convex domains in real normed spaces. -/
theorem compact_fixed (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x, f x = x := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨z,hz⟩ := hn
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn
    ⟨⟨z,hz⟩,mem_univ _⟩ (hf.dist continuous_id).continuousOn
  refine ⟨x,?_⟩
  by_contra h
  have hp := dist_pos.mpr h
  obtain ⟨y,hy⟩ := simplex_approx hc hv ⟨z,hz⟩ (half_pos hp) f hf
  exact (not_lt.mpr (hx (mem_univ y))) (hy.trans_lt (half_lt_self hp))


open MeasureTheory
variable {n k j : ℕ} {c b C D γ : ℝ} {S : ℝ → ℝ}
         {E : Type*} [NormedAddCommGroup E]

/-- For a nonincreasing profile, the middle-half mean lies between its edge values. -/
private theorem mean_between {N : ℕ} (hN : 2 ≤ N) (i : ℕ)
    (hS : Continuous S) (ha : Antitone S) :
    S (((i:ℝ)+3/4)/N) ≤ midMean N i S ∧ midMean N i S ≤ S (((i:ℝ)+1/4)/N) := by
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hconst (a : ℝ) : midMean N i (fun _ => a) = a := by
    rw [midMean,setIntegral_const,midCell_volume hN,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,mul_one_div_cancel (by positivity : 2*(N:ℝ) ≠ 0),one_mul]
  have hcmp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      (he : ∀ x ∈ midCell N i, f x ≤ g x) : midMean N i f ≤ midMean N i g :=
    mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo he)
      (by positivity : 0 ≤ 2*(N:ℝ))
  exact ⟨(hconst _).symm.trans_le (hcmp continuous_const hS fun _ hx => ha hx.2.le),
    (hcmp hS continuous_const fun _ hx => ha hx.1.le).trans_eq (hconst _)⟩

/-- (6.5)–(6.8). The gap has length 1/(2N), cancelling the full 2N
in the mesh density. This holds for each of the n differences separately. -/
theorem gap_drop (hn : 0 < n) (hk : 0 < k) {u : Fin (n+1) → E}
    (hS : Differentiable ℝ S) (ha : Antitone S)
    (hs : ∀ r : Fin (10*(n+1)*k), ∀ x ∈ meshCell n k r.val, x ∈ Ioo 0 1 →
      meshWeights k c b (meanJumps u) r / meshWidth n k ≤ -deriv S x)
    (i : Fin n) :
    ‖meanJumps u i‖ / (c*b) ≤ -adjacent (midSamples n S) i := by
  let l := ((i.val:ℝ)+3/4)/(n+1:ℝ)
  let r := ((i.val:ℝ)+5/4)/(n+1:ℝ)
  have hlr : l < r := div_lt_div_of_pos_right (by linarith) (by positivity)
  obtain ⟨x,hx,hder⟩ := exists_deriv_eq_slope S hlr hS.continuous.continuousOn hS.differentiableOn
  obtain ⟨a,hg,hm,hi⟩ := gap_cover hk i (Ioo_subset_Icc_self hx)
  have h := hs a x hm (hi hm)
  rw [meshWeights,mesh_density hk c b _ hg,hder,← neg_div] at h
  have hgap : ‖meanJumps u i‖ / (c*b) ≤ -(S r - S l) := by
    refine le_trans (le_of_eq ?_) ((le_div_iff₀ (sub_pos.mpr hlr)).mp h)
    rw [show r-l = 1/(2*(n+1:ℝ)) by dsimp [r,l]; field_simp; ring]
    field_simp
  have hN : 2 ≤ n+1 := by omega
  have hleft := (mean_between hN i.val hS.continuous ha).1
  have hright := (mean_between hN (i.val+1) hS.continuous ha).2
  have hl : S l ≤ midMean (n+1) i.val S := by simpa [l] using hleft
  have hr : midMean (n+1) (i.val+1) S ≤ S r := by
    simpa only [r,Nat.cast_add,Nat.cast_one,show (i.val:ℝ)+1+1/4 = (i.val:ℝ)+5/4 by ring] using hright
  exact hgap.trans (neg_le_neg (sub_le_sub hr hl))




/-- Signed propagation from the two one-sided estimates (5.10).
The subtracted increment is indexed in reflected order. -/
def signed (p m : Strengths n) : Strengths n :=
  WithLp.toLp 1 (fun i : Fin n => p i - m i.rev)

theorem pair_error {p m a : Strengths n} {d ε : ℝ}
    (hp : (∑ i, |p i - d * max (a i) 0|) ≤ ε)
    (hm : (∑ i : Fin n, |m i - d * max (-a i.rev) 0|) ≤ ε) :
    ‖signed p m - d • a‖ ≤ 2*ε := by
  rw [strengths_norm,two_mul]
  have hr := (Equiv.sum_comp (Fin.revPerm (n := n)) (fun i : Fin n =>
    |m i - d * max (-a i.rev) 0|)).trans_le hm
  refine le_trans ?_ (add_le_add hp hr)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change |p i - m i.rev - d * a i| ≤
    |p i - d * max (a i) 0| + |m i.rev - d * max (-a i.rev.rev) 0|
  rw [Fin.rev_rev,show p i - m i.rev - d * a i =
    (p i - d * max (a i) 0) - (m i.rev - d * max (-a i) 0) by
      rcases le_total 0 (a i) with h|h
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring]
  exact abs_sub _ _

/-- Conditional §6 matching on a compact convex product including arbitrary
path variables. The estimates are imposed only where all auxiliary variables
are fixed. The real Euler trial operator and its estimates must be supplied.
No differentiability of the trial operator in its parameters is required. -/
theorem match_grid (hK : IsCompact K) (hv : Convex ℝ K) (hne : K.Nonempty)
    (hn : 0 < n) (hk : 0 < k) (hj : 0 < j) (hg : 1 < γ)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1/2)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hcut : (2*C)*(3+D)*√c < shockCoeff γ / 4)
    (u : trialDomain n (√c*b) K → Fin (n+1) → E)
    (out star : trialDomain n (√c*b) K → CellMeans n)
    (move : trialDomain n (√c*b) K → K)
    (ho : Continuous out) (hs : Continuous star) (hm : Continuous move)
    (he : ∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
      ∃ (p m : Fin j → Strengths n) (W : ℝ), W ≤ D*j*b^3 ∧
        (∀ t, (∑ i, |p t i - deriv (jump γ) b * max (x.val.1 i) 0|) ≤ C*c*b^3) ∧
        (∀ t, (∑ i : Fin n, |m t i - deriv (jump γ) b * max (-x.val.1 i.rev) 0|) ≤ C*c*b^3) ∧
        ‖adjacent (out x) - ∑ i, signed (p i) (m i)‖ ≤ C*(c*j*b^3 + b^2*W))
    (hr : ∀ x, move x = (⟨x.val.2,x.property.2⟩ : K) →
      ∃ S : ℝ → ℝ, star x = midSamples n S ∧ Differentiable ℝ S ∧ Antitone S ∧
        eVariationOn S univ ≤ ENNReal.ofReal (C*b^6) ∧
        ∀ r : Fin (10*(n+1)*k), ∀ z ∈ meshCell n k r.val, z ∈ Ioo 0 1 →
          meshWeights k c b (meanJumps (u x)) r / meshWidth n k ≤ -deriv S z) :
    ∃ x, move x = (⟨x.val.2,x.property.2⟩ : K) ∧
      adjacent (star x) = adjacent (out x) ∧
      (∃ z : ℝ, ∀ i, star x i = out x i + z) ∧
      ‖adjacent (out x)‖ ≤ C*b^6 ∧
      ∀ i, ‖meanJumps (u x) i‖ / (c*b) ≤ -adjacent (out x) i := by
  let T := trialDomain n (√c*b) K
  have hrad := mul_pos (sqrt_pos.mpr (hb.trans_le hbc)) hb
  obtain ⟨_,h₁,h₂,h₃⟩ := matching_ball n hrad
  let F : T → T := fun x =>
    ⟨(radial (√c*b) (beforeProjection γ b j x.val.1 (star x) (out x)),(move x).val),
      radial_mem hrad _,(move x).property⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact (match_continuous (γ := γ) (b := b) (j := j) hrad
      continuous_subtype_val.fst hs ho).prodMk (continuous_subtype_val.comp hm)
  obtain ⟨x,hx⟩ := compact_fixed (h₂.prod hK) (h₃.prod hv) (h₁.prod hne) F hF
  have hx' : move x = (⟨x.val.2,x.property.2⟩ : K) :=
    Subtype.ext (congrArg (fun z : T => z.val.2) hx)
  obtain ⟨p,m,W,hW,hp,hnm,hres⟩ := he x hx'
  obtain ⟨S,hstar,hS,ha,hvar,hder⟩ := hr x hx'
  have hsv : ‖adjacent (star x)‖ ≤ C*b^6 := by
    rw [hstar,PiLp.norm_eq_of_L1]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*b^6)).mp
    refine (variation_means hn S).trans ?_
    exact iInf_le_of_le ⟨S,Filter.EventuallyEq.rfl⟩
      ((eVariationOn.mono S (subset_univ (Ioo 0 1))).trans hvar)
  let P := fun t => signed (p t) (m t)
  have hpulse (i : Fin j) : ‖P i - deriv (jump γ) b • x.val.1‖ ≤ 2*C*c*b^3 :=
    (pair_error (hp i) (hnm i)).trans_eq (by ring)
  have hrest : ‖(adjacent (out x) - adjacent (star x)) - ∑ i, P i‖ ≤
      (2*C)*(c*j*b^3 + b^6 + b^2*W) := by
    rw [sub_right_comm]
    refine (norm_sub_le _ _).trans ((add_le_add hres hsv).trans ?_)
    linarith only [le_trans (norm_nonneg _) hres,le_trans (norm_nonneg _) hsv]
  obtain ⟨hadj,hz⟩ := match_of_errors hg hj hb hbc hc (by positivity) hD hcut
    hW hpulse hrest (congrArg (fun z : T => z.val.1) hx.symm)
  refine ⟨x,hx',hadj,hz,hadj ▸ hsv,?_⟩
  rw [← hadj,hstar]
  exact gap_drop hn hk hS ha hder

end Glass.Fixed12

#print axioms Glass.Fixed12.compact_fixed
#print axioms Glass.Fixed12.match_grid
