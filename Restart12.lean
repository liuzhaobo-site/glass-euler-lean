import Trains12
import Solution12

/-! §§4.1, 6. The fifth run is read on the graph, not at t = 6.
All trace classes below are limits of the corresponding finite front rows. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace Glass.New12.Trains

abbrev Box := Set (ℝ × ℝ × ℝ)
variable {γ b c A V W M S δ B D H J ρ : ℝ} {K : Box} {k : ℕ}
  {U : Path} {p : State} {f : Profile}

def slopeTrace (γ b : ℝ) (U : Path) : Profile := fun x => U (6+(1-x)/chi γ b) x

/-- A finite section at Γ. The positions are encoded by the intercepts
of a slab at label six. No evolution of this slab is required. -/
def crossingFee (r : SlabData) (i : Fin r.m) :=
  (if 1-6*(3/4) < slabPos r 6 i then |(r.f i).left| else 0) +
  (if slabPos r 6 i < 6*(3/4) then |(r.f i).right| else 0)

structure Crossing (γ b A V W M δ B : ℝ) (K : Box) (p : State) (U : Path) (r : SlabData) :
    Prop where
  ordered : Monotone (slabPos r 6)
  crossing : SliceEq 1 (slopeTrace γ b U) (slabProfile γ r 6)
  base : slabState γ r 0 = p
  tail : r.p r.m = r.p 0
  wave : ∀ i : Fin r.m, (r.f i).OnRow γ δ W K (r.p i.val) (r.p (i.val+1)) (r.s i)
  mass : (∑ i, (r.f i).physicalMass) ≤ M
  small : ∀ i, (r.f i).Small γ V
  sound : (∑ i, (|(r.f i).left|+|(r.f i).right|)) ≤ A
  error : (∑ i, (r.f i).extra) ≤ B
  residual : (∑ i, (r.f i).extra) ≤ A*V
  fresh : (∑ i, crossingFee r i) ≤ A*V
  gain : RecordedGain γ 1 A 8 W B (U 0) (slopeTrace γ b U)

/-- Straight segments certify exit of the old portions. The measured mass
of portions that have not reached their directional threshold is charged. -/
theorem Crossing.flights {r : SlabData} (h : Crossing γ b A V W M δ B K p U r) :
    RecordedFlight 1 A V r := by
  refine ⟨crossingFee r,?_,h.fresh,?_,?_⟩
  · intro i
    unfold crossingFee
    split_ifs <;> positivity
  · intro i hi
    have hx : slabPos r 6 i ≤ 1-6*(3/4) := by
      by_contra! h'
      rw [crossingFee,ite_eq_left h'] at hi
      split_ifs at hi <;> linarith [abs_nonneg (r.f i).right]
    refine ⟨1,fun n => if n = 0 then 0 else 6,
      fun n => if n = 0 then 1 else slabPos r 6 i,
      fun _ => (slabPos r 6 i-1)/6,?_,rfl,rfl,by norm_num,rfl,?_,?_⟩
    · intro i _ j hj hij
      have hi : i = 0 := by change j ≤ 1 at hj; omega
      have hj' : j = 1 := by change j ≤ 1 at hj; omega
      norm_num [hi,hj']
    · intro k hk
      have : k = 0 := by omega
      norm_num [this]
      ring
    · intro _ _
      simp only [Bool.false_eq_true, ite_false]
      linarith
  · intro i hi
    have hx : 6*(3/4) ≤ slabPos r 6 i := by
      by_contra! h'
      rw [crossingFee,ite_eq_left h'] at hi
      split_ifs at hi <;> linarith [abs_nonneg (r.f i).left]
    refine ⟨1,fun n => if n = 0 then 0 else 6,
      fun n => if n = 0 then 0 else slabPos r 6 i,
      fun _ => slabPos r 6 i/6,?_,rfl,rfl,by norm_num,rfl,?_,?_⟩
    · intro i _ j hj hij
      have hi : i = 0 := by change j ≤ 1 at hj; omega
      have hj' : j = 1 := by change j ≤ 1 at hj; omega
      norm_num [hi,hj']
    · intro k hk
      have : k = 0 := by omega
      norm_num [this]
      ring
    · intro _ _
      simp only [ite_true]
      linarith

theorem Crossing.slice {r : SlabData} (h : Crossing γ b A V W M δ B K p U r) :
    RecordedSlice γ 1 A V 6 p (slopeTrace γ b U) r :=
  ⟨h.ordered,h.crossing,h.base,h.tail,⟨δ,W,K,h.wave⟩,h.small,h.sound,h.residual⟩

/-- A horizontal finite history is supplied on every passage. Only the
last history also needs a finite crossing ledger. -/
def History (γ b A V W M δ B : ℝ) (K : Box) (p : State) (k : ℕ) (U : Path) : Prop :=
  FiniteTracking γ 1 δ M B W A V K p U ∧
  (k = 4 → ∃ r, Crossing γ b A V W M δ B K p U r)

theorem History.horizontal (hg : 1 < γ) (h : History γ b A V W M δ B K p k U) :
    AnchoredTrial γ 1 8 δ M B W K p U ∧ RecordedTrial γ 1 A V W B p U := by
  obtain ⟨G,ι,fi,de,l,r,o,w,c',hs,ha⟩ := h.1
  exact ⟨hs.trial 1,by simpa only [div_one] using ha.record hg zero_lt_one hs⟩

theorem History.record (hg : 1 < γ) (h : History γ b A V W M δ B K p k U) :
    RecordedTrial γ 1 A V W B p (slices γ b k U) := by
  obtain ⟨z,hz,hf,he⟩ := (h.horizontal hg).2
  by_cases hk : k = 4
  · subst k
    obtain ⟨r,hr⟩ := h.2 rfl
    have h₀ : slices γ b 4 U 0 = U 0 := by funext x; simp [slices]
    have h₆ : slices γ b 4 U 6 = slopeTrace γ b U := by funext x; simp [slices,slopeTrace]
    refine ⟨fun t => if t = 6 then r else z t,?_,by simpa using hr.flights,?_⟩
    · intro t ht
      by_cases ht' : t = 6
      · subst t
        simpa [h₆] using hr.slice
      simp only [show slices γ b 4 U t = U t by funext x; simp [slices,ht'],ite_eq_right ht']
      exact hz t ht
    · intro t ht
      rw [h₀]
      by_cases ht' : t = 6
      · subst t
        rw [h₆]
        exact hr.gain
      rw [show slices γ b 4 U t = U t by funext x; simp [slices,ht']]
      exact he t ht
  rw [show slices γ b k U = U by funext t x; simp [slices,hk]]
  exact ⟨z,hz,hf,he⟩

theorem histories_near (hg : 1 < γ) (hk : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {b A V W M δ B H : ℝ} {k : ℕ} {p : State} {U : Path},
      0 < H → 0 ≤ W → M+B ≤ H → History γ b A V W M δ B K p k U →
      ∀ t ∈ Icc (0:ℝ) 8, Near 1 p (2*(D*H)) (slices γ b k U t) := by
  obtain ⟨C,hC,h₁⟩ := anchored_estimates hg hk
  obtain ⟨E,hE,h₂⟩ := slab_mass hg hk
  refine ⟨max C E,hC.trans_le (le_max_left _ _),?_⟩
  intro b A V W M δ B H k p U hH hW hm h t ht
  by_cases hx : k = 4 ∧ t = 6
  · obtain ⟨r,hr⟩ := h.2 hx.1
    have hu := slab_near (γ := γ) (L := 1) hr.ordered
    rw [hr.base] at hu
    have he := near_slice_eq hu (EventuallyEq.symm hr.crossing)
    rw [show slices γ b k U t = slopeTrace γ b U by funext x; simp [slices,hx.1,hx.2,slopeTrace]]
    have h₃ := (h₂ r hr.wave hr.mass hr.error).trans ((mul_le_mul_of_nonneg_left hm hE.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right C E) hH.le))
    exact ⟨he.1,he.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₃ (by norm_num)))⟩
  rw [show slices γ b k U t = U t by funext x; simp only [slices,ite_eq_right hx]]
  exact (budget_mono (h₁ (by norm_num : (0:ℝ) < 8) hW hm (h.horizontal hg).1).1
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left C E) hH.le)
      (by norm_num))).2 t ht


/-- Reading the chosen trace on an injective graph only changes a singleton
in each positive horizontal section. The initial slice is prescribed exactly. -/
def mark (γ b : ℝ) (k : ℕ) (f g : Profile) (U : Path) : Path :=
  fun t x => if t = 0 then f x
    else if k = 4 ∧ x = 1-(t-6)*chi γ b then g x else U t x

variable {g : Profile}

theorem mark_zero : mark γ b k f g U 0 = f := by funext x; simp [mark]

theorem mark_slice (hi : SliceEq 1 (U 0) f) (t : ℝ) :
    SliceEq 1 (mark γ b k f g U t) (U t) := by
  by_cases ht : t = 0
  · rw [ht,mark_zero]
    exact EventuallyEq.symm hi
  unfold SliceEq
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (1-(t-6)*chi γ b))] with x hx
  simp [mark,ht,hx]

theorem mark_terminal (hg : 1 < γ) :
    SliceEq 1 (slices γ b 4 (mark γ b 4 f g U) 6) g := by
  have hχ := chi_pos hg b
  unfold SliceEq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h₁ : 6+(1-x)/chi γ b ≠ 0 := by
    have := sub_pos.mpr hx.2
    positivity
  have h₂ : x = 1-((6+(1-x)/chi γ b)-6)*chi γ b := by
    rw [add_sub_cancel_left,div_mul_cancel₀ _ hχ.ne']
    ring
  simp only [slices, and_self, ite_true, mark, ite_eq_right h₁, true_and, ite_eq_left h₂]

theorem mark_admissible (hi : SliceEq 1 (U 0) f) (h : Admissible γ 1 8 U) :
    Admissible γ 1 8 (mark γ b k f g U) := by
  let Z := mark γ b k f g U
  have hs : (fun z : ℝ × ℝ => Z z.1 z.2) =ᵐ[volume.restrict (strip 1 8)]
      (fun z => U z.1 z.2) := by
    rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict]
    have : SFinite (dx 1) := by unfold dx; infer_instance
    have he : ∀ᵐ z ∂(volume.restrict (Ioo (0:ℝ) 8)).prod (dx 1),
        z.2 ≠ 1-(z.1-6)*chi γ b := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd
        (show Measurable (fun z : ℝ × ℝ => 1-(z.1-6)*chi γ b) by fun_prop)).compl).mpr
      exact Eventually.of_forall fun t =>
        ae_restrict_of_ae (volume.ae_ne (1-(t-6)*chi γ b))
    have ht : ∀ᵐ z ∂(volume.restrict (Ioo (0:ℝ) 8)).prod (dx 1), z.1 ≠ 0 := by
      apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun measurable_fst measurable_const).compl).mpr
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with t h'
      exact Eventually.of_forall fun _ => h'
    filter_upwards [he,ht] with z h₁ h₂
    simp [Z,mark,h₁,h₂]
  have hw (E Q : State → ℝ) (φ : Test) : weak 1 8 Z E Q φ = weak 1 8 U E Q φ := by
    unfold weak
    apply integral_congr_ae
    filter_upwards [hs] with z hz
    change Z z.1 z.2 = U z.1 z.2 at hz
    rw [hz]
  obtain ⟨hmeas,⟨P,hP,hp,hv⟩,hw',hent⟩ := h
  refine ⟨hmeas.congr hs.symm,⟨P,hP,hp,?_⟩,fun i φ hφ => (hw _ _ _).trans (hw' i φ hφ),
    fun E Q he φ hφ hn => (hent E Q he φ hφ hn).trans_eq (hw _ _ _).symm⟩
  intro t ht
  filter_upwards [hv t ht,show ∀ᵐ x ∂dx 1, Z t x = U t x from mark_slice hi t] with x hx he
  change Z t x ∈ P
  rw [he]
  exact hx


private theorem compact_section {F : ℕ → Profile} (hρ : 0 < ρ)
    (hh : ∀ n, Near 1 p ρ (F n)) :
    ∃ g : Profile, Near 1 p ρ g ∧ ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧
      Tendsto (fun n => l1 1 (F (l n)) g) atTop (𝓝 0) := by
  obtain ⟨g,hg,ht⟩ := slice_compact zero_lt_one hρ hh
  have hm (n : ℕ) := ((eventually_ge_atTop n |>.filter_mono along_le).and
    (ht.eventually (gt_mem_nhds (show 0 < 1 / ((n:ℝ)+1) by positivity)))).exists
  choose l hl hl' using hm
  refine ⟨g,hg,l,tendsto_atTop_mono hl tendsto_id,?_⟩
  exact squeeze_zero (fun n => l1_nonneg _ _ _) (fun n => (hl' n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Compactness for horizontal slices and the graph jointly. The
graph limit is recorded on the admissible spacetime representative. -/
theorem history_limit (hg : 1 < γ) (hk : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {b A V W M H : ℝ} {k : ℕ} {p : State} {F : ℕ → Path}
      {δ B : ℕ → ℝ} {f : Profile},
      0 < H → 0 ≤ W → closedBall p (D*H) ⊆ {u | Physical γ u} →
      Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) →
      (∀ n, 0 ≤ B n) → (∀ n, M + B n ≤ H) →
      (∀ n, History γ b A V W M (δ n) (B n) K p k (F n)) →
      Integrable f (dx 1) → Tendsto (fun n => l1 1 (F n 0) f) atTop (𝓝 0) →
      ∃ U : Path, U 0 = f ∧ Budget 1 8 p (D*H) U ∧ TimeLip 1 8 U ∧ Admissible γ 1 8 U ∧
        Near 1 p (D*H) (slices γ b k U 6) ∧
        IntervalTracking γ 1 A V (slices γ b k U) p ∧
        ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧
          ∀ t ∈ Icc (0:ℝ) 8, Tendsto
            (fun n => l1 1 (slices γ b k (F (l n)) t) (slices γ b k U t)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h₁⟩ := anchored_compact hg hk
  obtain ⟨E,hE,h₂⟩ := histories_near hg hk
  let D := 2*max C E
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro b A V W M H k p F δ B f hH hW hphys hδ hB hnn hb ht hi hinit
  have h₈ : (0:ℝ) < 8 := by norm_num
  have h₃ : 2*(C*H) ≤ D*H := by unfold D; rw [mul_assoc]; gcongr; exact le_max_left _ _
  have h₄ : 2*(E*H) ≤ D*H := by unfold D; rw [mul_assoc]; gcongr; exact le_max_right _ _
  obtain ⟨U,m,hm,hu,hl,had,h₀,htend⟩ := h₁ zero_lt_one h₈ hH hW
    ((closedBall_subset_closedBall h₃).trans hphys) hδ hB hb (fun n => ((ht n).horizontal hg).1)
  have hu₀ := h₀ f hi hinit
  have hu' := budget_mono hu h₃
  have hn (n : ℕ) (t : ℝ) (h : t ∈ Icc (0:ℝ) 8) :
      Near 1 p (D*H) (slices γ b k (F n) t) := by
    have hz := h₂ hH hW (hb n) (ht n) t h
    exact ⟨hz.1,hz.2.trans (ENNReal.ofReal_le_ofReal h₄)⟩
  obtain ⟨g,hg',l,hl',hg₆⟩ := compact_section (mul_pos hD hH)
    (fun n => hn (m n) 6 (by norm_num))
  let Z := mark γ b k f g U
  have hz (t : ℝ) : SliceEq 1 (Z t) (U t) := mark_slice hu₀ t
  have hz' (t : ℝ) (h : t ∈ Icc (0:ℝ) 8) : Near 1 p (D*H) (Z t) :=
    near_slice_eq (hu'.2 t h) (EventuallyEq.symm (hz t))
  have hni (t : ℝ) (h : t ∈ Icc (0:ℝ) 8) := (hz' t h).1
  have hzl : LipBound 1 8 (C*H*W) Z := by
    intro s hs t h
    rw [l1_of_eq (hz t) (hz s)]
    exact hl s hs t h
  have hnear (t : ℝ) (h : t ∈ Icc (0:ℝ) 8) : Near 1 p (D*H) (slices γ b k Z t) := by
    by_cases hx : k = 4 ∧ t = 6
    · obtain ⟨rfl,rfl⟩ := hx
      exact near_slice_eq hg' (EventuallyEq.symm (mark_terminal hg))
    rw [show slices γ b k Z t = Z t by funext x; simp only [slices,ite_eq_right hx]]
    exact hz' t h
  have hml := hm.tendsto_atTop.comp hl'
  have hconv (t : ℝ) (h : t ∈ Icc (0:ℝ) 8) :
      Tendsto (fun n => l1 1 (slices γ b k (F ((m ∘ l) n)) t) (slices γ b k Z t))
        atTop (𝓝 0) := by
    by_cases hx : k = 4 ∧ t = 6
    · obtain ⟨rfl,rfl⟩ := hx
      apply hg₆.congr
      intro n
      exact (l1_of_eq (f := slices γ b 4 (F (m (l n))) 6) EventuallyEq.rfl
        (show SliceEq 1 (slices γ b 4 Z 6) g from mark_terminal hg)).symm
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hl'.eventually (htend ε hε)] with n hh
    have hz₁ (Y : Path) : slices γ b k Y t = Y t := by funext x; simp only [slices,ite_eq_right hx]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _),hz₁,hz₁,
      l1_of_eq EventuallyEq.rfl (hz t)]
    exact hh t h
  refine ⟨Z,mark_zero,⟨lip_continuous hni hzl,hz'⟩,⟨hni,C*H*W,by positivity,hzl⟩,
    mark_admissible hu₀ had,hnear 6 (by norm_num),?_,m ∘ l,hml,hconv⟩
  exact recorded_tracking (F := fun n => slices γ b k (F ((m ∘ l) n))) hg zero_lt_one
    (mul_pos hD hH) hphys hW (fun n => hnn _) (hB.comp hml)
    hnear (fun _ => hn _) hconv (fun n => (ht _).record hg)


/-- A single finite approximation problem. In particular this does not
assume an interval solution, convergence away from the initial slice,
or tracking estimates on a limiting path. -/
def Ready (γ b J H : ℝ) (K : Box) (k : ℕ) (f : Profile) : Prop :=
  ∃ (W M : ℝ) (δ B : ℕ → ℝ) (F : ℕ → Path),
    0 ≤ W ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) ∧
    (∀ n, 0 ≤ B n) ∧ (∀ n, M+B n ≤ H) ∧
    (∀ n, History γ b (J*amp γ f) (J*size γ f) W M (δ n) (B n) K
      (reference γ) k (F n)) ∧ Tendsto (fun n => l1 1 (F n 0) f) atTop (𝓝 0)

/-- Each output is the actual next input; the bounds on intermediate
inputs and the final trace follow from the finite mass budget. -/
structure Restarted (γ J c b : ℝ) (F : ℕ → Profile) (U : ℕ → Path) : Prop
    extends Chain γ J c b F U where
  end_eq : ∀ k < 5, F (k+1) = slices γ b k (U k) 6
  admissible : ∀ k < 5, Admissible γ 1 8 (U k)
  time : ∀ k < 5, TimeLip 1 8 (U k)
  budget : ∀ k < 5, Budget 1 8 (reference γ) (c*b) (U k)
  final : Near 1 (reference γ) (c*b) (F 5)

private theorem widen {r r' : ℝ} (h : Near 1 p r f) (hr : r ≤ r') :
    Near 1 p r' f := ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal hr)⟩

theorem restart_five {R : ℝ} (hg : 1 < γ) (hk : IsCompact K) (hR : 0 < R) :
    ∃ G ε : ℝ, 1 ≤ G ∧ 0 < ε ∧
    ∀ {b c J r : ℝ} {f : Profile},
      0 < r → G^5*r ≤ c*b → c*b ≤ ε →
      Near 1 (reference γ) r f →
      (∀ k < 5, ∀ g : Profile, Near 1 (reference γ) (G^k*r) g →
        Ready γ b J (R*(G^k*r)) K k g) →
      ∃ (F : ℕ → Profile) (U : ℕ → Path), F 0 = f ∧
        Restarted γ J c b F U ∧ (∀ k ≤ 5, Near 1 (reference γ) (G^k*r) (F k)) := by
  classical
  obtain ⟨D,hD,H⟩ := history_limit hg hk
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨η,hη,hphys⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨ε,E,hε,_,hi⟩ := initial hg hp
  let G := max 1 (D*R)
  have hG : 1 ≤ G := le_max_left _ _
  have hG' : 0 < G := zero_lt_one.trans_le hG
  refine ⟨G,min η ε,hG,lt_min hη hε,?_⟩
  intro b c J r f hr hcut hsmall hf hready
  let p := reference γ
  let rad (k : ℕ) := G^k*r
  have hr₀ (k : ℕ) : 0 < rad k := by unfold rad; positivity
  have hr₅ (k : ℕ) (h : k ≤ 5) : rad k ≤ c*b :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG h) hr.le).trans hcut
  have hs (k : ℕ) (g : Profile) : ∃ X : Path, k < 5 → Near 1 p (rad k) g →
      X 0 = g ∧ Near 1 p (rad (k+1)) (slices γ b k X 6) ∧
      Admissible γ 1 8 X ∧ TimeLip 1 8 X ∧ Budget 1 8 p (c*b) X ∧
      IntervalTracking γ 1 (J*amp γ g) (J*size γ g) (slices γ b k X) p := by
    by_cases ht : k < 5 ∧ Near 1 p (rad k) g
    · obtain ⟨W,M,δ,B,Y,hW,hδ,hB,hn,hb,hh,ht'⟩ := hready k ht.1 g ht.2
      have h₁ : D*(R*rad k) ≤ rad (k+1) := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (D*R)) (hr₀ k).le).trans_eq
          (by unfold rad G; rw [pow_succ]; ring)
      have h₂ := h₁.trans (hr₅ (k+1) ht.1)
      have h₃ : closedBall p (D*(R*rad k)) ⊆ {u | Physical γ u} :=
        (closedBall_subset_closedBall (h₂.trans (hsmall.trans (min_le_left _ _)))).trans hphys
      obtain ⟨X,h₀,hu,hl,ha,hv,htt,_⟩ := H (mul_pos hR (hr₀ k)) hW h₃ hδ hB hn hb hh
        ht.2.1 ht'
      exact ⟨X,fun _ _ => ⟨h₀,widen hv h₁,ha,hl,budget_mono hu h₂,htt⟩⟩
    exact ⟨fun _ => g,fun h₁ h₂ => False.elim (ht ⟨h₁,h₂⟩)⟩
  choose X hx using hs
  let F : ℕ → Profile := Nat.rec f (fun k g => slices γ b k (X k g) 6)
  let U : ℕ → Path := fun k => X k (F k)
  have hgood (k : ℕ) (h : k ≤ 5) : Near 1 p (rad k) (F k) := by
    induction k with
    | zero => simpa [rad,F] using hf
    | succ k ih => exact (hx k (F k) h (ih (by omega))).2.1
  have ht (k : ℕ) (h : k < 5) := hx k (F k) h (hgood k h.le)
  have hint (k : ℕ) (h : k ≤ 5) : IntegrableOn (sal γ (F k)) (Ioo 0 1) := by
    obtain ⟨z,he,hv⟩ := hi (hr₀ k) ((hr₅ k h).trans (hsmall.trans (min_le_right _ _))) (hgood k h)
    have hz : Integrable z (dx 1) :=
      bv_unit_integrable (hv.trans_lt ENNReal.ofReal_lt_top).ne
    exact hz.congr he.symm
  have hc : Chain γ J c b F U :=
    ⟨hint,fun k h => widen (hgood k h.le) (hr₅ k h.le),fun k h => (ht k h).1,
      fun _ _ => EventuallyEq.rfl,fun k h => (ht k h).2.2.2.2.2⟩
  exact ⟨F,U,rfl,⟨hc,fun _ _ => rfl,fun k h => (ht k h).2.2.1,fun k h => (ht k h).2.2.2.1,
    fun k h => (ht k h).2.2.2.2.1,widen (hgood 5 le_rfl) (hr₅ 5 le_rfl)⟩,hgood⟩


section Ledger
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L R : ℕ → Finset ι} {G : FrontHistory}
  {Q : MeetingOrder ι G.N L R} {w : ι → ℝ} {r : SlabData} {C : ℝ}

/-- A tag in a crossing row may belong to a different slab than every
other tag. No common time level is imposed on the crossing. -/
structure Tagged (γ b V W M δ B : ℝ) (K : Box) (p : State) (U : Path) (r : SlabData)
    (G : FrontHistory) (Q : MeetingOrder ι G.N L R) (w : ι → ℝ) where
  ordered : Monotone (slabPos r 6)
  crossing : SliceEq 1 (slopeTrace γ b U) (slabProfile γ r 6)
  base : slabState γ r 0 = p
  tail : r.p r.m = r.p 0
  wave : ∀ i : Fin r.m, (r.f i).OnRow γ δ W K (r.p i.val) (r.p (i.val+1)) (r.s i)
  mass : (∑ i, (r.f i).physicalMass) ≤ M
  small : ∀ i, (r.f i).Small γ V
  error : (∑ i, (r.f i).extra) ≤ B
  tags : Fin r.m → Finset ι
  once : Set.PairwiseDisjoint (↑(univ : Finset (Fin r.m))) tags
  left : ∀ j, |(r.f j).left| ≤ ∑ i ∈ (tags j).filter (fun i => Q.family i = 0), w i
  right : ∀ j, |(r.f j).right| ≤ ∑ i ∈ (tags j).filter (fun i => Q.family i = 2), w i
  extra : ∀ j, (r.f j).extra ≤ ∑ i ∈ (tags j).filter (fun i => Q.family i = 3), w i
  live : ∀ j, ∀ i ∈ tags j, ∃ n ≤ G.N, ∃ t ∈ Set.Icc (G.t n) (G.t (n+1)),
    Q.born i ≤ n ∧ n < Q.died i ∧ 6 ≤ t ∧ G.position n t (Q.pos n i) = slabPos r 6 j

omit [DecidableEq ι] in
private theorem old_position (h : G.LabelHistory12 Q w γ 1 C A V)
    (hu : G.Evolves γ δ M B W K p U) {i : ι} (hi : Q.born i = 0)
    {n : ℕ} (hn : n ≤ G.N) (hd : n < Q.died i) {t : ℝ} (ht : G.t n ≤ t) :
    (Q.family i = 0 → G.position n t (Q.pos n i) ≤ 1-t*(3/4)) ∧
    (Q.family i = 2 → t*(3/4) ≤ G.position n t (Q.pos n i)) := by
  have step (k : ℕ) (hk : k ≤ n) (s : ℝ) (hs : G.t k ≤ s)
      (hl : Q.family i = 0 → G.position k (G.t k) (Q.pos k i) ≤ 1-G.t k*(3/4))
      (hr : Q.family i = 2 → G.t k*(3/4) ≤ G.position k (G.t k) (Q.pos k i)) :
      (Q.family i = 0 → G.position k s (Q.pos k i) ≤ 1-s*(3/4)) ∧
      (Q.family i = 2 → s*(3/4) ≤ G.position k s (Q.pos k i)) := by
    obtain ⟨h₁,h₂⟩ := h.speeds k (hk.trans hn) i (by omega) (by omega)
    rw [G.position_eq k s (G.t k)]
    constructor
    · intro he
      linarith only [hl he,mul_le_mul_of_nonneg_left (h₁ he) (sub_nonneg.mpr hs)]
    · intro he
      linarith only [hr he,mul_le_mul_of_nonneg_left (h₂ he) (sub_nonneg.mpr hs)]
  have start (k : ℕ) (hk : k ≤ n) :
      (Q.family i = 0 → G.position k (G.t k) (Q.pos k i) ≤ 1-G.t k*(3/4)) ∧
      (Q.family i = 2 → G.t k*(3/4) ≤ G.position k (G.t k) (Q.pos k i)) := by
    induction k with
    | zero =>
      have h₀ := h.start i hi (by omega)
      rw [hu.2.2.1] at h₀ ⊢
      simp only [zero_mul,sub_zero]
      exact ⟨fun _ => h₀.2,fun _ => h₀.1⟩
    | succ k ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      rw [h.join k (by omega) i (by omega) (by omega)]
      exact step k (by omega) _ (hu.2.1 (Set.mem_Iic.mpr (by omega))
        (Set.mem_Iic.mpr (by omega)) (Nat.le_succ k)) h₁ h₂
  exact step n le_rfl t ht (start n le_rfl).1 (start n le_rfl).2

variable (z : Tagged γ b V W M δ B K p U r G Q w)
include z

omit [Fintype ι] in
private theorem Tagged.count (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (m : Fin r.m → ℝ)
    (h : ∀ j, m j ≤ ∑ i ∈ z.tags j ∩ s, w i) : (∑ j, m j) ≤ ∑ i ∈ s, w i := by
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin r.m))) (fun j => z.tags j ∩ s) := by
    intro i hi j hj hij
    exact (z.once hi hj hij).mono (inter_subset_left) (inter_subset_left)
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [← sum_biUnion hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)
  intro i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact (mem_inter.mp hj).2

omit [Fintype ι] in
private theorem Tagged.pair (hw : ∀ i, 0 ≤ w i) (j : Fin r.m) (s : Finset ι)
    (P T : Prop) [Decidable P] [Decidable T]
    (hl : ∀ i ∈ z.tags j, Q.family i = 0 → P → i ∈ s)
    (hr : ∀ i ∈ z.tags j, Q.family i = 2 → T → i ∈ s) :
    (if P then |(r.f j).left| else 0) + (if T then |(r.f j).right| else 0) ≤
      ∑ i ∈ z.tags j ∩ s, w i := by
  let l := (z.tags j).filter (fun i => Q.family i = 0 ∧ P)
  let d := (z.tags j).filter (fun i => Q.family i = 2 ∧ T)
  have h₁ : (if P then |(r.f j).left| else 0) ≤ ∑ i ∈ l, w i := by
    by_cases hp : P
    · simpa [l,hp] using z.left j
    rw [ite_eq_right hp]
    exact sum_nonneg fun i _ => hw i
  have h₂ : (if T then |(r.f j).right| else 0) ≤ ∑ i ∈ d, w i := by
    by_cases ht : T
    · simpa [d,ht] using z.right j
    rw [ite_eq_right ht]
    exact sum_nonneg fun i _ => hw i
  have hd : Disjoint l d := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (show (0:Fin 4) ≠ 2 by decide) (((mem_filter.mp hi).2.1).symm.trans
      (mem_filter.mp hj).2.1)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← sum_union hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨he,ha,hb⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨he,hl i he ha hb⟩
  · obtain ⟨he,ha,hb⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨he,hr i he ha hb⟩

/-- The accumulated fresh mass and the full acoustic mass on the inclined
row follow from the prefix estimate and single use of each crossing tag. -/
theorem Tagged.toCrossing (h : G.LabelHistory12 Q w γ 1 C A V)
    (hu : G.Evolves γ δ M B W K p U)
    (he : RecordedGain γ 1 A 8 W B (U 0) (slopeTrace γ b U)) :
    Crossing γ b A V W M δ B K p U r := by
  have hn := Q.prefix_mass w h.nonneg h.coeff h.small h.localCost G.N le_rfl
  let old := univ.filter (fun i => Q.born i ≤ 0)
  let all := univ.filter (fun i => Q.born i ≤ G.N)
  have hsub : old ⊆ all := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (Nat.zero_le _)⟩
  have hf : (∑ i ∈ all \ old, w i) ≤ A*V := by
    rw [sum_sdiff_eq_sub hsub]
    exact hn.1.trans h.fresh
  have hall (j) (i) (hi : i ∈ z.tags j) : Q.born i ≤ G.N := by
    obtain ⟨n,hn,_,_,hb,_⟩ := z.live j i hi
    exact hb.trans hn
  have hy (j) (i) (hi : i ∈ z.tags j) (hi' : 0 < Q.born i) : i ∈ all \ old :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hall j i hi⟩,fun e =>
      hi'.not_ge (mem_filter.mp e).2⟩
  refine ⟨z.ordered,z.crossing,z.base,z.tail,z.wave,z.mass,z.small,?_,z.error,?_,?_,he⟩
  · refine le_trans ?_ (show Q.moving w G.N ≤ A by
      have h₀ : 0 ≤ Q.moving w 0 := sum_nonneg fun i _ => h.nonneg i
      linarith only [hn.2.1,(Q.moving_le w h.nonneg G.N).2,h.acoustic,h₀])
    apply z.count h.nonneg
    intro j
    simpa only [ite_true] using z.pair h.nonneg j
      (univ.filter (fun i => Q.born i ≤ G.N ∧ Q.family i ≠ 1)) True True
      (fun i hi he _ => mem_filter.mpr ⟨mem_univ _,hall j i hi,by rw [he]; decide⟩)
      (fun i hi he _ => mem_filter.mpr ⟨mem_univ _,hall j i hi,by rw [he]; decide⟩)
  · refine le_trans (z.count h.nonneg _ _ ?_) hf
    intro j
    refine (z.extra j).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => h.nonneg i))
    intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hi,hy j i hi (h.initial i hh)⟩
  · refine le_trans (z.count h.nonneg _ _ ?_) hf
    intro j
    unfold crossingFee
    apply z.pair h.nonneg
    · intro i hi hi₀ hx
      apply hy j i hi
      apply Nat.pos_of_ne_zero
      intro h₀
      obtain ⟨n,hn,t,ht,_,hd,hs,hp⟩ := z.live j i hi
      have he₀ := (old_position h hu h₀ hn hd ht.1).1 hi₀
      linarith only [hx,hp,he₀,hs]
    · intro i hi hi₂ hx
      apply hy j i hi
      apply Nat.pos_of_ne_zero
      intro h₀
      obtain ⟨n,hn,t,ht,_,hd,hs,hp⟩ := z.live j i hi
      have he₂ := (old_position h hu h₀ hn hd ht.1).2 hi₂
      linarith only [hx,hp,he₂,hs]
end Ledger


/-- (6.2)–(6.3) at the output of the finite restarts. With c and the
initial radius small as stated, no limiting path, grid estimates,
integrability or pointwise speed bounds need be supplied. -/
theorem restart_forward {R : ℝ} (hg : 1 < γ) (hk : IsCompact K) (hR : 0 < R)
    (hJ : 1 ≤ J) :
    ∃ G ε E : ℝ, 1 ≤ G ∧ 0 < ε ∧ 0 < E ∧
    ∀ {n j : ℕ} {a : Strengths n} {C D c b r : ℝ}
      {S : ℕ → ℝ → ℝ} {T : Fin j → ℝ → ℝ} {f : Profile},
      0 < n → 0 < b → b ≤ 1 → c ≤ ε → E ≤ D → 0 < r → G^5*r ≤ c*b →
      Series γ C c b a j S T →
      (∃ z, S 0 =ᵐ[dx 1] z ∧ eVariationOn z (Ioo 0 1) ≤ ENNReal.ofReal (D*c*j*b^3)) →
      S j = sal γ f → Near 1 (reference γ) r f → ampNN γ f ≤ ENNReal.ofReal (D*b^2) →
      (∀ k < 5, ∀ g : Profile, Near 1 (reference γ) (G^k*r) g →
        Ready γ b J (R*(G^k*r)) K k g) →
      ∃ (F : ℕ → Profile) (U : ℕ → Path), F 0 = f ∧ Restarted γ J c b F U ∧
        let u := midSamples n (incoming γ (F 5))
        let s := midSamples n (sal γ (F 5))
        Forward γ C D c b j a u s ∧
        ∀ i, |(u i).1| ≤ 1/4 ∧ |Real.log (acousticC γ (u i).1 (s i))| ≤ b/8 := by
  obtain ⟨G,η,hG,hη,H⟩ := restart_five hg hk hR
  obtain ⟨ζ,E,hζ,hE,hp⟩ := prepare hg hJ
  obtain ⟨ξ,Q,hξ,hQ,hs⟩ := speed_test hg
  refine ⟨G,min η (min ζ (min ξ (1/(16*Q)))),E,hG,by positivity,hE,?_⟩
  intro n j a C D c b r S T f hn hb hb' hc hD hr hcut ht h₀ he hf ha hready
  have hG₀ := zero_lt_one.trans_le hG
  have hcb := (show 0 < G^5*r by positivity).trans_le hcut
  have hc₀ : 0 < c := pos_of_mul_pos_left hcb hb.le
  have hbc : c*b ≤ c := mul_le_of_le_one_right hc₀.le hb'
  obtain ⟨h₁,h₂,h₃,h₄⟩ : c ≤ η ∧ c ≤ ζ ∧ c ≤ ξ ∧ c ≤ 1/(16*Q) := by
    simpa only [le_min_iff] using hc
  obtain ⟨F,U,hf₀,hrest,_⟩ := H hr hcut (hbc.trans h₁) hf hready
  refine ⟨F,U,hf₀,hrest,?_,?_⟩
  · exact hp hD (hbc.trans h₂) ht h₀ (by rw [hf₀]; exact he)
      (by rw [hf₀]; exact ha) hrest.toChain
  intro i
  obtain ⟨hq,hχ⟩ := hs hn hcb (hbc.trans h₃) hrest.final i
  have hq' := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 16*Q)).mp h₄) hb.le
  exact ⟨hq.trans (by linarith only [hq',hb']),hχ.trans (by linarith only [hq'])⟩

end Glass.New12.Trains

#print axioms Glass.New12.Trains.Tagged.toCrossing
#print axioms Glass.New12.Trains.mark_admissible
#print axioms Glass.New12.Trains.history_limit
#print axioms Glass.New12.Trains.restart_five
#print axioms Glass.New12.Trains.restart_forward

