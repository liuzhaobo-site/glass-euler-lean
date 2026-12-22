import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mass12
import Paper.Sections.SymmetricCost
import Paper.Sections.SortPath
import Next.BranchTie
import Next.BranchMass

/-! (8.7), (9.2) and (9.3) for the twelve-page version.
Joint continuity is needed only on the time slab. No choice of
maximizing times enters the update. The final section relates this
to Next's state trajectories, after undoing their sorting permutations.
No identification of the two launch tables is made. -/
noncomputable section
open Real MeasureTheory Set
open scoped Matrix.Norms.Operator Classical
namespace Glass.Reverse12
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {T : Type*} [TopologicalSpace T] {H y z b σ w : ℝ}
    {X Y : T → ℝ → ℝ}

/-- Recenter a rightward primitive at the continuously chosen passing time
of its assigned leftward wave. The path identity works on either side
of the assignment. Only the quarter-speed bands and the prescribed start
are used for the crossing, independently of any mass bound. -/
theorem assigned_update (hH : 2048 ≤ H) (hz : z ∈ Icc (-1) 3)
    (hy : y ∈ Icc (-1/8) (9/8))
    (hX : ContinuousOn (Function.uncurry X) (univ ×ˢ Icc 0 H))
    (hY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 H))
    (hf : ∀ p, Flights H z (X p) (Y p)) :
    ∃ (τ : T → ℝ) (U : T → ℝ → ℝ), Continuous τ ∧
      ContinuousOn (Function.uncurry U) (univ ×ˢ Icc 0 H) ∧
      ∀ p, τ p ∈ Icc 0 H ∧ Y p (τ p) = y ∧
        (∀ t ∈ Icc 0 H, Y p t = y → t = τ p) ∧ U p (τ p) = y ∧
        |U p 0| ≤ 2*H ∧
        (∀ s ∈ Icc 0 H, U p s = y + ∫ t in τ p..s, deriv (X p) t) ∧
        (∀ s t, U p s - U p t = X p s - X p t) := by
  have hh : 0 ≤ H := by linarith
  have ha (p : T) : StrictAntiOn (Y p) (Icc 0 H) := by
    intro s hs t ht hst
    linarith [((hf p).secants hs ht hst.le).2.1]
  have hb (p : T) : y ∈ Icc (Y p H) (Y p 0) :=
    ⟨by linarith [(hf p).final hH hz.2,hy.1],by linarith [(hf p).start,hz.1,hy.2]⟩
  obtain ⟨τ,hτ,hpass⟩ := cell_hit (a := fun _ => y) hh hY ha continuous_const hb
  let U (p : T) (s : ℝ) := y + (X p s - X p (τ p))
  have ht : Continuous (fun p => X p (τ p)) :=
    hX.comp_continuous (continuous_id.prodMk hτ) (fun p => ⟨mem_univ _,(hpass p).1⟩)
  refine ⟨τ,U,hτ,continuousOn_const.add (hX.sub (ht.comp continuous_fst).continuousOn),?_⟩
  intro p
  obtain ⟨hp,he,hu,_⟩ := hpass p
  obtain ⟨_,hl⟩ := (hf p).xl
  refine ⟨hp,he,hu,by simp [U],?_,?_,fun s t => by unfold U; ring⟩
  · have h₀ := left_mem_Icc.mpr hh
    have hlow := ((hf p).secants h₀ hp hp.1).1
    have hconst := (LipschitzWith.const (0:ℝ) (α := ℝ)).lipschitzOnWith (s := Icc 0 H)
    have hupp := secant_of_ae_speed (g := -5/4) hconst hl (by
      filter_upwards [(hf p).speed] with s hs
      obtain ⟨v,_,hv,_,hv',_⟩ := hs
      exact ⟨0,v,hasDerivAt_const _ _,hv,by linarith [hv'.2]⟩) 0 h₀ (τ p) hp hp.1
    unfold U
    exact abs_le.mpr ⟨by linarith [hy.1,hp.2],by linarith [hy.2,hp.1]⟩
  · intro s hs
    rw [(hl.mono (uIcc_subset_Icc hp hs)).absolutelyContinuousOnInterval.integral_deriv_eq_sub]


/- The compact convex factor for all assigned rightward paths. Encode
the velocity band by closed secant inequalities, which survive uniform
limits. The bound on positions is imposed for all times. -/
abbrev Window (H : ℝ) := ↥(Icc (0:ℝ) H)

def RightBand (H : ℝ) (f : Window H → ℝ) : Prop :=
  (∀ t, f t ∈ Icc (-2*H) (2*H)) ∧
  ∀ s t : Window H, (s:ℝ) ≤ (t:ℝ) → f t - f s ∈ Icc (3/4*((t:ℝ)-s)) (5/4*((t:ℝ)-s))

def pathBand (H : ℝ) : Set C(Window H, ℝ) := {f | RightBand H f}

theorem RightBand.lip {f : Window H → ℝ} (h : RightBand H f) (s t : Window H) :
    dist (f s) (f t) ≤ 2 * dist s t := by
  rw [Real.dist_eq,Subtype.dist_eq,Real.dist_eq]
  rcases le_total (s:ℝ) (t:ℝ) with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)]
    exact abs_le.mpr ⟨by linarith [(h.2 s t he).2],by linarith [(h.2 s t he).1]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  exact abs_le.mpr ⟨by linarith [(h.2 t s he).1],by linarith [(h.2 t s he).2]⟩

theorem pathBand_geometry (H : ℝ) :
    IsCompact (pathBand H) ∧ Convex ℝ (pathBand H) ∧ (pathBand H).Nonempty := by
  refine ⟨ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_,?_,?_⟩
  · have he : ContinuousMap.toFun '' pathBand H = {f | RightBand H f} := by
      ext f
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact hg
      · intro hf
        change RightBand H f at hf
        have hl : LipschitzWith 2 f := LipschitzWith.of_dist_le_mul (by
          intro s t
          simpa using hf.lip s t)
        exact ⟨⟨f,hl.continuous⟩,hf,rfl⟩
    rw [he]
    unfold RightBand
    rw [ofPred_and]
    refine (isCompact_pi_infinite fun _ => isCompact_Icc).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_Icc.preimage (show Continuous (fun f : Window H → ℝ => f t - f s) by fun_prop)
  · apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε/2,by positivity,fun s t hst f => ?_⟩
    exact (RightBand.lip f.property s t).trans_lt (by linarith)
  · intro f hf g hg a b ha hb he
    change RightBand H f at hf
    change RightBand H g at hg
    refine ⟨fun t => convex_Icc _ _ (hf.1 t) (hg.1 t) ha hb he,?_⟩
    intro s t hst
    change a * f t + b * g t - (a * f s + b * g s) ∈ _
    rw [show a * f t + b * g t - (a * f s + b * g s) =
      a • (f t - f s) + b • (g t - g s) by simp only [smul_eq_mul]; ring]
    exact convex_Icc _ _ (hf.2 s t hst) (hg.2 s t hst) ha hb he
  · refine ⟨⟨Subtype.val,continuous_subtype_val⟩,?_⟩
    change RightBand H Subtype.val
    exact ⟨fun t => ⟨by linarith [t.property.1,t.property.2],
      by linarith [t.property.1,t.property.2]⟩,fun s t hst => ⟨by linarith,by linarith⟩⟩

theorem assigned_factor (hH : 2048 ≤ H) (hz : z ∈ Icc (-1) 3)
    (hy : y ∈ Icc (-1/8) (9/8))
    (hX : ContinuousOn (Function.uncurry X) (univ ×ˢ Icc 0 H))
    (hY : ContinuousOn (Function.uncurry Y) (univ ×ˢ Icc 0 H))
    (hf : ∀ p, Flights H z (X p) (Y p)) :
    ∃ (τ : T → ℝ) (U : T → ↥(pathBand H)), Continuous τ ∧ Continuous U ∧
      ∀ p, τ p ∈ Icc 0 H ∧ Y p (τ p) = y ∧
        (∀ t ∈ Icc 0 H, Y p t = y → t = τ p) ∧
        ∀ s : Window H, (U p).val s = y + ∫ t in τ p..(s:ℝ), deriv (X p) t := by
  obtain ⟨τ,V,hτ,hV,h⟩ := assigned_update hH hz hy hX hY hf
  have hc : Continuous (fun q : T × Window H => V q.1 q.2) :=
    hV.comp_continuous (continuous_fst.prodMk continuous_snd.subtype_val)
      (fun q => ⟨mem_univ _,q.2.property⟩)
  let U : T → C(Window H, ℝ) := fun p =>
    ⟨fun s => V p s,hc.comp (continuous_const.prodMk continuous_id)⟩
  have hu : Continuous U := ContinuousMap.continuous_of_continuous_uncurry U hc
  have hband (p : T) : U p ∈ pathBand H := by
    obtain ⟨ht,_,_,he,_,_,hs⟩ := h p
    obtain ⟨_,hl⟩ := (hf p).xl
    have hconst := (LipschitzWith.const (0:ℝ) (α := ℝ)).lipschitzOnWith (s := Icc 0 H)
    have hd (s t : Window H) (hst : (s:ℝ) ≤ (t:ℝ)) :
        V p t - V p s ∈ Icc (3/4*((t:ℝ)-s)) (5/4*((t:ℝ)-s)) := by
      rw [hs]
      refine ⟨((hf p).secants s.property t.property hst).1,?_⟩
      have hupp := secant_of_ae_speed (g := -5/4) hconst hl (by
        filter_upwards [(hf p).speed] with r hr
        obtain ⟨v,_,hv,_,hv',_⟩ := hr
        exact ⟨0,v,hasDerivAt_const _ _,hv,by linarith [hv'.2]⟩) _ s.property _ t.property hst
      linarith
    refine ⟨?_,hd⟩
    intro t
    change V p t ∈ Icc (-2*H) (2*H)
    rcases le_total (τ p) (t:ℝ) with hle | hle
    · have hh := hd ⟨τ p,ht⟩ t hle
      simp only at hh
      constructor <;> linarith [hh.1,hh.2,ht.1,t.property.2,hy.1,hy.2]
    have hh := hd t ⟨τ p,ht⟩ hle
    simp only at hh
    constructor <;> linarith [hh.1,hh.2,ht.2,t.property.1,hy.1,hy.2]
  refine ⟨τ,fun p => ⟨U p,hband p⟩,hτ,hu.subtype_mk _,fun p => ?_⟩
  obtain ⟨ht,he,ha,_,_,hv,_⟩ := h p
  exact ⟨ht,he,ha,fun s => hv _ s.property⟩

variable {N : ℕ} {Z : ℕ → ℝ} {P : T → ℝ → ℕ → ℝ}
    {H₀ φ : ℝ → ℝ} {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]
    {m Xₐ : T → ℝ → ι → ℝ}

def multiplier (hN : 0 < N) (Z : ℕ → ℝ) (P : T → ℝ → ℕ → ℝ)
    (y : ℝ) (p : T) (s : ℝ) := ((theta hN Z (P p s) y)^8)⁻¹

theorem multiplier_continuous (hN : 0 < N) (Z : ℕ → ℝ) (y : ℝ)
    (hP : ∀ i, 1 ≤ i → i ≤ N →
      ContinuousOn (fun q : T × ℝ => P q.1 q.2 i) (univ ×ˢ Icc 0 H)) :
    ContinuousOn (Function.uncurry (multiplier hN Z P y)) (univ ×ˢ Icc 0 H) := by
  have ht : ContinuousOn (fun q : T × ℝ => theta hN Z (P q.1 q.2) y)
      (univ ×ˢ Icc 0 H) := by
    unfold theta raw
    refine continuousOn_const.inf (continuousOn_const.sup ?_)
    refine ContinuousOn.finset_inf'_apply
      (f := fun j (q : T × ℝ) => candidate Z (P q.1 q.2) y (j+1)) _ ?_
    intro j hj
    have hl := hP (j+1) (by omega) (by have := Finset.mem_range.mp hj; omega)
    exact (continuousOn_const.add
      (((continuousOn_const.sub hl).sup continuousOn_const).div_const 8)).sub continuousOn_const
  refine (ht.pow 8).inv₀ ?_
  intro q _
  have hn : 0 < theta hN Z (P q.1 q.2) y :=
    lt_min (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  exact (pow_pos hn 8).ne'

/-- Symmetric extension of the sorted pair cost to all trials, including
ties. For rigid active groups this is exactly the i<j formula below. -/
def weightedPairs (hN : 0 < N) (Z : ℕ → ℝ) (P : T → ℝ → ℕ → ℝ)
    (H₀ φ : ℝ → ℝ) (w y : ℝ) (m X : T → ℝ → ι → ℝ) (p : T) (s : ℝ) :=
  (multiplier hN Z P y p s)^2 *
    meshDensity H₀ φ w y s (X p 0) (m p s) (X p s)

def updateWeight (hN : 0 < N) (Z : ℕ → ℝ) (P : T → ℝ → ℕ → ℝ)
    (H₀ φ : ℝ → ℝ) (H w : ℝ) (y : κ → ℝ) (m X : T → ℝ → ι → ℝ)
    (W₀ : T → κ → ℝ) (p : T) (r : κ) :=
  W₀ p r + w * sSup (weightedPairs hN Z P H₀ φ w (y r) m X p '' Icc 0 H)

variable {W₀ : T → κ → ℝ} {Y₀ : κ → ℝ}

omit [Fintype κ] in
theorem updateWeight_spec (hN : 0 < N) (Z : ℕ → ℝ) (Y₀ : κ → ℝ)
    (hh : 0 ≤ H) (hw : 0 < w) (hc : IsCutProfile H₀) (hf : IsLeafKernel φ)
    (hP : ∀ i, 1 ≤ i → i ≤ N →
      ContinuousOn (fun q : T × ℝ => P q.1 q.2 i) (univ ×ˢ Icc 0 H))
    (hm : ∀ i, ContinuousOn (fun q : T × ℝ => m q.1 q.2 i) (univ ×ˢ Icc 0 H))
    (hx : ∀ i, ContinuousOn (fun q : T × ℝ => Xₐ q.1 q.2 i) (univ ×ˢ Icc 0 H))
    (hn : ∀ p s, s ∈ Icc 0 H → ∀ i, 0 ≤ m p s i) (hW : Continuous W₀) :
    let W := updateWeight hN Z P H₀ φ H w Y₀ m Xₐ W₀
    Continuous W ∧ ∀ p r, W₀ p r ≤ W p r ∧
      ∃ t ∈ Icc 0 H, W p r = W₀ p r + w * weightedPairs hN Z P H₀ φ w (Y₀ r) m Xₐ p t ∧
        ∀ s ∈ Icc 0 H, W₀ p r + w * weightedPairs hN Z P H₀ φ w (Y₀ r) m Xₐ p s ≤ W p r := by
  have h0 : Continuous (fun p => Xₐ p 0) := continuous_pi fun i =>
    (hx i).comp_continuous (f := fun p => (p,0)) (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _,left_mem_Icc.mpr hh⟩)
  have hd (r) : ContinuousOn (Function.uncurry (weightedPairs hN Z P H₀ φ w (Y₀ r) m Xₐ))
      (univ ×ˢ Icc 0 H) := (multiplier_continuous hN Z (Y₀ r) hP |>.pow 2).mul
    (meshDensity_continuous hc hf w (Y₀ r) H (fun p => Xₐ p 0) m Xₐ h0 hm hx)
  have hb (p : T) : H ∈ Icc (0:ℝ) H := right_mem_Icc.mpr hh
  refine ⟨continuous_pi fun r => ((continuous_apply r).comp hW).add
    (continuous_const.mul (cell_max_continuous (hd r) continuous_const hb)),?_⟩
  intro p r
  obtain ⟨t,ht,he,hmax⟩ := cell_max_attains (hd r) hb p
  unfold updateWeight
  rw [he]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hw.le ?_),t,ht,rfl,?_⟩
  · refine mul_nonneg (sq_nonneg _) (div_nonneg (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_) (by norm_num))
    exact mul_nonneg (mul_nonneg (mul_nonneg (hn p t ht i) (hn p t ht j)) (abs_nonneg _))
      (hf.nonneg _)
  · intro s hs
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmax s hs) hw.le)

omit [TopologicalSpace T] in
theorem weightedPairs_sorted {L : ℕ} (hN : 0 < N) (Z : ℕ → ℝ)
    (P : T → ℝ → ℕ → ℝ) (p : T) (s : ℝ) (hc : IsCutProfile H₀) (hw : 0 < w)
    (e : Fin L ≃ ι) (hz : Monotone (Xₐ p 0 ∘ e))
    (hr : ∀ i j, 0 < groupWeight H₀ w (Xₐ p 0 ∘ e) s i j →
      Xₐ p s (e j) - Xₐ p s (e i) = Xₐ p 0 (e j) - Xₐ p 0 (e i)) :
    weightedPairs hN Z P H₀ φ w y m Xₐ p s =
      (multiplier hN Z P y p s)^2 *
        cellCostDensity (fun _ : Unit => fun _ => m p s ∘ e)
          (fun _ _ => Xₐ p s ∘ e) (fun _ => groupWeight H₀ w (Xₐ p 0 ∘ e)) φ y w () s :=
  congrArg ((multiplier hN Z P y p s)^2 * ·)
    (meshDensity_sorted hc φ hw y s (Xₐ p 0) (m p s) (Xₐ p s) e hz hr)

theorem assigned_mass_continuous (hb : 0 < b) (hs : 0 < σ)
    (Z : ℕ → ℝ) (Y₀ : κ → ℝ) (i : ℕ) (hi : 1 ≤ i)
    {W : T → κ → ℝ} (hc : Continuous W) (hn : ∀ p r, 0 ≤ W p r) :
    Continuous (fun p r => targetMass b σ (∑ j, W p j) (W p r) (Y₀ r) Z i) := by
  refine continuous_pi fun r => ?_
  have hsum : Continuous (fun p => ∑ j, W p j) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp hc
  refine (continuous_const.mul ((continuous_apply r).comp hc)).div
    (continuous_const.mul (continuous_const.add hsum)) ?_
  intro p
  have ha : 0 ≤ ∑ j, W p j := Finset.sum_nonneg fun j _ => hn p j
  have hi' : 0 < i := by omega
  positivity

section NextStates
open LeafTable
variable {n k : ℕ} {γ c : ℝ} {hw : meshWidth 0 k ∈ Ioc (0:ℝ) (1/16)}
    {A : ∀ ψ : Order H k n, MatrixField c b ψ}
    {u : ∀ ψ : Order H k n, Branch c b ψ → ℝ → EState H k n}

def originalState (u : ∀ ψ : Order H k n, Branch c b ψ → ℝ → EState H k n)
    (x : Domain H c b k n) (s : ℝ) :=
  let ψ := Tuple.sort x.2.val.1.1
  swapState ψ.symm (u ψ ⟨x,chamber_mem_sort x⟩ s)

/-- Local continuity in each sorted chart descends to global continuity
by uniqueness and intertwining at ties. No continuous sorting is used. -/
theorem originalState_continuous (hh : 0 ≤ H)
    (hs : ∀ ψ, Solves γ H₀ hw (A ψ) (u ψ))
    (htie : ∀ ψ ρ x (hp : x ∈ chamber ψ) (hq : x ∈ chamber ρ),
      Intertwines H₀ hw (A ψ) (A ρ) ⟨x,hp⟩ ⟨x,hq⟩) :
    ContinuousOn (Function.uncurry (originalState u)) (univ ×ˢ Icc 0 H) := by
  apply chamber_continuousOn_prod_subtype
  intro ψ
  refine ((continuous_swapState ψ.symm).comp_continuousOn (hs ψ).cont).congr ?_
  intro q hq
  let x := q.1.val
  let ρ := Tuple.sort x.2.val.1.1
  have he := (hs ψ).tie (hs ρ) hh (htie ψ ρ x q.1.property (chamber_mem_sort x)) hq.2
  change swapState ρ.symm (u ρ ⟨x,chamber_mem_sort x⟩ q.2) =
    swapState ψ.symm (u ψ q.1 q.2)
  change u ρ ⟨x,chamber_mem_sort x⟩ q.2 =
    swapState (relabel ψ ρ) (u ψ q.1 q.2) at he
  rw [he]
  generalize u ψ q.1 q.2 = v
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (Prod.ext (funext fun l => ?_) rfl)
  · simp [relabel]
  · rcases l with (i|i)|i
    · change v.2.1 (la (ψ.symm (ρ (ρ.symm i)))) = v.2.1 (la (ψ.symm i))
      rw [Equiv.apply_symm_apply]
    · rfl
    · rfl

/-- Apply (9.3) to the rightward centres, positive parts of signed
balances and principal observations in the original labelling. The
choice of principal slots is explicit since Next's launch table used
a different generation rule. -/
theorem solved_update (hh : 0 ≤ H)
    (hs : ∀ ψ, Solves γ H₀ hw (A ψ) (u ψ))
    (htie : ∀ ψ ρ x (hp : x ∈ chamber ψ) (hq : x ∈ chamber ρ),
      Intertwines H₀ hw (A ψ) (A ρ) ⟨x,hp⟩ ⟨x,hq⟩)
    (hc : IsCutProfile H₀) (hf : IsLeafKernel φ)
    (hN : 0 < N) (Z : ℕ → ℝ) (d : ℕ → TrialLabels H k n) :
    let v := originalState u
    let P := fun x t i => (v x t).1.2 (d i)
    let M := fun x t i => max ((v x t).2.1 (la i)) 0
    let X := fun x t => (v x t).1.1
    let W₀ := fun x : Domain H c b k n => x.1.val
    let W := updateWeight hN Z P H₀ φ H (meshWidth 0 k) (meshCenter k) M X W₀
    Continuous W ∧ (∀ x r, W₀ x r ≤ W x r) ∧
      (0 < b → ∀ σ : ℝ, 0 < σ → ∀ i, 1 ≤ i → Continuous
        (fun x r => targetMass b σ (∑ j, W x j) (W x r) (meshCenter k r) Z i)) := by
  intro v P M X W₀ W
  have h := originalState_continuous hh hs htie
  have hd (i) := (dCenterCLM (d i)).continuous.comp_continuousOn h
  have hm₀ (i) := ((balanceCLM (la i)).continuous.comp_continuousOn h).sup (continuousOn_const (c := (0:ℝ)))
  have hx₀ (i) := (aCenterCLM i).continuous.comp_continuousOn h
  have hW : Continuous W₀ := continuous_subtype_val.comp continuous_fst
  obtain ⟨he,hm⟩ := updateWeight_spec (P := P) (m := M) (Xₐ := X)
    hN Z (meshCenter k) hh hw.1 hc hf
    (fun i _ _ => hd i) hm₀ hx₀
    (fun _ _ _ _ => le_max_right _ _) hW
  refine ⟨he,fun x r => (hm x r).1,fun hb σ hσ i hi => ?_⟩
  exact assigned_mass_continuous hb hσ Z (meshCenter k) i hi he
    (fun x r => (x.1.property.1 r).1.trans (hm x r).1)
end NextStates

end Glass.Reverse12

#print axioms Glass.Reverse12.assigned_update
#print axioms Glass.Reverse12.pathBand_geometry
#print axioms Glass.Reverse12.assigned_factor
#print axioms Glass.Reverse12.updateWeight_spec
#print axioms Glass.Reverse12.weightedPairs_sorted
#print axioms Glass.Reverse12.originalState_continuous
#print axioms Glass.Reverse12.solved_update

