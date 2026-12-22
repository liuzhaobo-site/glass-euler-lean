import CrossGeometry12
import FrameSeparation12
import AuxiliaryRate12
import MetricCoordinates12
import SignedEndpointLip12

/-! Assembly of a physical crossing at small mesh. All constants
are from compact coordinate sets, independent of the two histories. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
open Interaction12

theorem link_load {γ r δ : ℝ} {p q p' q' : Triple} (i : Fin 3) (hq : ‖q‖ ≤ r)
    (hq' : ‖q'‖ ≤ 1) (hd : δ ≤ r) :
    (link γ p q).load (link γ p' q') i δ ≤ 4*r := by
  have he : (link γ p q).rest i ≤ 2*r := by
    unfold Link.rest
    refine (Finset.sum_le_sum (fun j _ => (entry_le q j).trans hq)).trans ?_
    rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hh := (mul_le_of_le_one_right (abs_nonneg (entry q i)) ((entry_le q' i).trans hq')).trans
    ((entry_le q i).trans hq)
  change δ+(link γ p q).rest i+ |entry q i| * |entry q' i| ≤ _
  linarith only [hh,he,hd]

variable {γ δ r B s α g : ℝ} {K : Set Triple} {d : Bool} {p q p' q' : Triple} {i : Fin 3}

theorem PairFront.geometry (hg : 1 < γ) (h : PairFront γ δ K d p q p' q' i α s)
    (b : ErrorFrame γ B K) (hp : p ∈ K) (hp' : p' ∈ K)
    (hr : r ≤ 1) (ha : |α| ≤ r) (hq : ‖q‖ ≤ r) (hq' : ‖q'‖ ≤ r)
    (hd : 0 ≤ δ) (hd' : δ ≤ r) (hs : |s| ≤ 2) (hstat : i = 1 → s = 0)
    (hG : 0 < g) (hg₁ : g ≤ 1) (hg₂ : 4*g*B ≤ 1)
    (hr₁ : B^4*r ≤ g) (hr₂ : 8*B^2*r ≤ 1) (hr₃ : 5*B*r ≤ 3*g)
    (hsharp : ‖q'-(q-waveSlot i (orient d*α))‖ ≤
      B* |α| *(link γ p q).demand (link γ p' q') i δ) :
    Geometry γ δ d p q p' q' i α s (B^2) g := by
  have hB := b.scale
  have hB₀ : 0 ≤ B := by linarith
  have hBB : B ≤ B^2 := by nlinarith
  have hB' : B+2 ≤ B^2 := by nlinarith
  have hq₀ := hq.trans hr
  have hq₀' := hq'.trans hr
  have hα := ha.trans hr
  have hL : B^2*(link γ p q).load (link γ p' q') i δ ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_left (link_load (γ := γ) (p := p) (p' := p') i hq hq₀' hd') (sq_nonneg B),hr₂]
  have hQ : ‖q'-q‖ ≤ 2* |α| := by
    let w := waveSlot i (orient d*α)
    have hw : ‖w‖ = |α| := by cases d <;> simp [w,orient,waveSlot_norm]
    have hh : q'-q = q'-(q-w)-w := by abel
    have he := (link γ p q).load_nonneg (link γ p' q') i hd
    have hx := (mul_le_mul_of_nonneg_right hBB he).trans hL
    rw [hh]
    refine (norm_sub_le _ _).trans ?_
    rw [hw]
    have h₀ := hsharp.trans (mul_le_mul_of_nonneg_left (Link.demand_le _ _ _ _) (by positivity))
    unfold w
    linarith only [h₀,mul_le_mul_of_nonneg_right hx (abs_nonneg α),abs_nonneg α]
  have hP : ‖p'-p‖ ≤ B* |α| := by
    cases d
    · rw [h.2.1,sub_self,norm_zero]
      positivity
    rw [h.2.1]
    exact b.fronts i p hp α hα
  have hz : ‖(p',q')-(p,q)‖ ≤ B* |α| := by
    rw [Prod.norm_def]
    exact max_le hP (hQ.trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _)))
  have hu := box_mem hp hq₀
  have hv := box_mem hp' hq₀'
  have hh : anchor γ d p q ∈ K := h.accuracy.1
  have hT : |∑ j, (piece γ s p' q' j-piece γ s p q j)| ≤ B* |α| *δ := by
    apply b.tilt p p' q q' i α s δ _ hd
    cases d
    · exact Or.inr h
    exact Or.inl h
  refine ⟨by linarith,hG,hg₁,hd,hα,?_,hq₀,hL,fun j => (b.coeff j _ hv).trans hBB,
    ?_,?_,?_,?_,hT.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBB (abs_nonneg _)) hd),?_,hstat,?_,?_,?_,?_⟩
  · rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans hr₁
  · intro hi
    exact (b.coeff_away i hi _ hv).trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hB₀).trans
      (mul_le_mul_of_nonneg_right hBB (abs_nonneg _)))
  · intro j
    exact ⟨(abs_sub _ _).trans ((add_le_add (b.speed j _ hu) hs).trans hB'),
      (abs_sub _ _).trans ((add_le_add (b.speed j _ hv) hs).trans hB')⟩
  · intro j
    rw [pow_two,mul_assoc]
    exact (b.coeff_lip j _ hu _ hv).trans (mul_le_mul_of_nonneg_left hz hB₀)
  · intro j
    rw [pow_two,mul_assoc]
    exact (b.speed_lip j _ hu _ hv).trans (mul_le_mul_of_nonneg_left hz hB₀)
  · exact hsharp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBB (abs_nonneg _))
      ((add_nonneg hd (Link.rest_nonneg _ _)).trans (Link.demand_lower _ _ _ _)))
  · intro _
    have he : |orient d*entry q i| ≤ 1 := by
      rw [abs_mul,show |orient d| = 1 by cases d <;> simp [orient],one_mul]
      exact (entry_le q i).trans hq₀
    have hm : (anchor γ d p q,orient d*entry q i,α) ∈ spanBox K :=
      ⟨hh,abs_le.mp he,abs_le.mp hα⟩
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < B by linarith)
      exact (show B*(2*g) ≤ 1 by linarith [mul_nonneg hG.le hB₀]).trans (b.slope_away i _ hm)
    exact ((le_abs_self _).trans (b.slope i _ hm)).trans hBB
  · exact (b.connector d i p hp q hq₀).trans (mul_le_mul_of_nonneg_right hBB (norm_nonneg _))
  · exact (b.front _ _ _ _ _ hd h.accuracy).trans (mul_le_mul_of_nonneg_right hBB hd)
  intro j hj
  exact b.separated hg hp hh hr hq hd hd' ha hg₂ hr₃ h.accuracy hj _

end Glass.MixedGrid12
end

/-! Large mesh and auxiliary fronts are paid for directly. Only fine
physical crossings need the genuine nonlinear signed estimate. -/
noncomputable section
open Real Set Filter
namespace Glass.MixedGrid12
open Interaction12 Evolution12

structure Scale (γ : ℝ) (K : Set Triple) (B g r κ T : ℝ) : Prop where
  frame : ErrorFrame γ B K
  gap : 0 < g
  gap_one : g ≤ 1
  gap_small : 4*g*B ≤ 1
  positive : 0 < r
  one : r ≤ 1
  margin : B^4*r ≤ g
  radius : 8*B^2*r ≤ 1
  separation : 5*B*r ≤ 3*g
  absorb : 250*(3*(B^2)^2)^4 ≤ κ*g
  reserve : 0 ≤ κ
  small : κ*r ≤ 1
  charge : 0 < T
  fine : 250*(3*(B^2)^2)^4 ≤ T
  coarse : 3*(5*(B^3)^2+κ*B^3) ≤ T*r
  endpoint : ∀ p ∈ K, ∀ p' ∈ K, ∀ q q' : Triple, ‖q‖ ≤ r → ‖q'‖ ≤ r →
    ‖q'-q‖ ≤ B*(‖p'-p‖+‖signedFan γ p' q'-signedFan γ p q‖)
  sharp : ∀ i d p q p' q' α s δ, p ∈ K → 0 ≤ δ → |α| ≤ r → ‖q‖ ≤ r → ‖q'‖ ≤ r →
    PairFront γ δ K d p q p' q' i α s →
    ‖q'-(q-waveSlot i (orient d*α))‖ ≤ B* |α| *(link γ p q).demand (link γ p' q') i δ

variable {γ B g r κ T H δ s : ℝ} {K : Set Triple} {p q p' q' : Triple}
    {f : SliceFront} {d : Bool} {P Q : Fin 3 → ℝ → ℝ}
    (z : Scale γ K B g r κ T)

def expenditure (γ : ℝ) (p q p' q' : Triple) (κ s : ℝ) (P Q : Fin 3 → ℝ → ℝ) :=
    (∑ j, priced κ (Q j) s (fanSpeed γ p' q' j) (entry q' j)) -
    (∑ j, priced κ (P j) s (fanSpeed γ p q j) (entry q j))

include z in
theorem Scale.rough
    (hp : p ∈ K) (hp' : p' ∈ K) (hq : ‖q‖ ≤ r) (hq' : ‖q'‖ ≤ r)
    (hs : |s| ≤ 2)
    (hv : ‖p'-p‖+‖signedFan γ p' q'-signedFan γ p q‖ ≤ B*size f)
    (hP : ∀ i, ReservePair H (size f) (fun v => sideDelta d i v (family f)) (P i) (Q i))
    (hh : κ*H ≤ 1) :
    expenditure γ p q p' q' κ s P Q ≤ T*r*size f := by
  have b := z.frame
  have hB := b.scale
  have hB₀ : 0 ≤ B := by linarith
  have h₀ : B ≤ B^2 := by nlinarith
  have h₁ : B^2 ≤ B^3 := pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide)
  have h₂ : B+2 ≤ B^3 := by nlinarith
  have hσ := (sizes f).1
  have hu := box_mem hp (hq.trans z.one)
  have hw := box_mem hp' (hq'.trans z.one)
  have h₃ : ‖q'-q‖ ≤ B^2*size f := by
    rw [pow_two,mul_assoc]
    exact (z.endpoint _ hp _ hp' q q' hq hq').trans (mul_le_mul_of_nonneg_left hv hB₀)
  have h₄ : ‖(p',q')-(p,q)‖ ≤ B^2*size f := by
    rw [Prod.norm_def]
    exact max_le (((le_add_of_nonneg_right (norm_nonneg _)).trans hv).trans
      (mul_le_mul_of_nonneg_right h₀ hσ)) h₃
  refine le_trans ?_ (mul_le_mul_of_nonneg_right z.coarse hσ)
  apply rough_rate (x := link γ p q) (y := link γ p' q') hP z.reserve hh
    (by linarith) hσ
  · intro i
    exact ⟨(abs_sub _ _).trans ((add_le_add (b.speed i _ hu) hs).trans h₂),
      (abs_sub _ _).trans ((add_le_add (b.speed i _ hw) hs).trans h₂)⟩
  · intro i
    exact (b.speed_lip i _ hu _ hw).trans
      ((mul_le_mul_of_nonneg_left h₄ hB₀).trans_eq (by ring))
  · exact fun i => (entry_le q i).trans (hq.trans z.one)
  exact fun i => (waveComponent_error i q' q).trans
    (h₃.trans (mul_le_mul_of_nonneg_right h₁ hσ))

include z in
theorem Scale.cross (hg : 1 < γ)
    (hp : p ∈ K) (hp' : p' ∈ K) (hq : ‖q‖ ≤ r) (hq' : ‖q'‖ ≤ r)
    (hf : if d then f.OnRow γ δ 2 K p p' s ∧ signedFan γ p' q' = signedFan γ p q
      else f.OnRow γ δ 2 K (signedFan γ p q) (signedFan γ p' q') s ∧ p' = p)
    (hP : ∀ i, ReservePair H (size f) (fun v => sideDelta d i v (family f)) (P i) (Q i))
    (hd : 0 ≤ δ) (hs : |s| ≤ 2) (hm : SignedMotion f s)
    (hsize : size f ≤ r) (hh : κ*H ≤ 1) :
    expenditure γ p q p' q' κ s P Q ≤ T*(δ*f.physicalMass+f.extra) := by
  have hB := z.frame.scale
  have hmove {u v : Triple} (h : f.OnRow γ δ 2 K u v s) : ‖v-u‖ ≤ B*size f := by
    cases f with
    | auxiliary e =>
      rw [h.2.2.1,size,SliceFront.physicalMass,SliceFront.extra,zero_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    | wave a i α =>
      rw [h.2.1,size,SliceFront.physicalMass,SliceFront.extra,add_zero]
      exact z.frame.fronts i u h.2.2.1 α h.2.2.2.2.1
  have hv : ‖p'-p‖+‖signedFan γ p' q'-signedFan γ p q‖ ≤ B*size f := by
    cases d
    · rw [hf.2,sub_self,norm_zero,zero_add]
      have h := hmove hf.1
      rwa [hf.2] at h
    rw [hf.2,sub_self,norm_zero,add_zero]
    exact hmove hf.1
  have hr := z.rough hp hp' hq hq' hs hv hP hh
  cases f with
  | auxiliary e =>
    simp only [size,SliceFront.physicalMass,SliceFront.extra,mul_zero,zero_add] at hr ⊢
    exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right z.charge.le z.one)
      (norm_nonneg _))
  | wave a i α =>
    simp only [size,SliceFront.physicalMass,SliceFront.extra,family,add_zero] at hP hr hsize ⊢
    by_cases hδ : δ ≤ r
    · have ha : PairFront γ δ K d p q p' q' i α s := by
        cases d
        · exact ⟨hf.1.2.2,hf.2,hf.1.2.1⟩
        exact ⟨hf.1.2.2,hf.1.2.1,hf.2⟩
      have hstat : i = 1 → s = 0 := by
        intro hi
        simpa [SignedMotion,SliceFront.Moves,hi] using hm
      have hsharp := z.sharp i d p q p' q' α s δ hp hd hsize hq hq' ha
      have geom := ha.geometry hg z.frame hp hp' z.one hsize hq hq'
        hd hδ hs hstat z.gap z.gap_one z.gap_small z.margin z.radius z.separation hsharp
      have hc := geom.crossing hg ha
      have hu := (mul_le_mul_of_nonneg_left ((entry_le q i).trans hq) z.reserve).trans z.small
      have hw := (mul_le_mul_of_nonneg_left hsize z.reserve).trans z.small
      exact (hc.rate hP z.reserve hh hu hw z.absorb).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z.fine hd) (abs_nonneg _)).trans_eq
          (by ring))
    rw [← mul_assoc]
    exact hr.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_not_ge hδ) z.charge.le) (abs_nonneg _))

end Glass.MixedGrid12
end

/-! Actual signed fans directly instantiate the metric on the two
physical histories. The coefficient D is used only to compare to
the norm of the vector of conserved quantities. -/
noncomputable section
open Set Real
namespace Glass.MixedGrid12
open Interaction12 Evolution12

variable {γ δ ρ r B s α κ T g D M : ℝ} {K L : Set Triple}
    {p q : Triple} {i : Fin 3} {f : SliceFront}

theorem grow_accuracy (hKL : K ⊆ L) (h : FrontAccuracy γ δ K p i α s) :
    FrontAccuracy γ δ L p i α s := by
  obtain ⟨hp,hp',hα,hs⟩ := h
  refine ⟨hKL hp,hKL hp',hα,?_⟩
  by_cases hb : α ≤ 0 ∨ i = 1
  · rw [ite_eq_left hb] at hs ⊢
    exact hs
  rw [ite_eq_right hb] at hs ⊢
  exact ⟨hs.1,hs.2.1,fun a ha => hKL (hs.2.2 a ha)⟩

theorem grow_row (hKL : K ⊆ L) (h : f.OnRow γ δ 2 K p q s) :
    f.OnRow γ δ 2 L p q s := by
  cases f with
  | wave a i σ => exact ⟨h.1,h.2.1,grow_accuracy hKL h.2.2⟩
  | auxiliary e => exact ⟨hKL h.1,hKL h.2.1,h.2.2⟩

def Scale.metric (hg : 1 < γ)
    (z : Scale γ (insert (equilibrium γ) K) B g r κ T)
    (w : Coordinates γ ρ r D M K) (hr : ρ ≤ r) : LocalMetric γ ρ κ D M T K where
  q p y := entry (w.get p y)
  c p y := fanSpeed γ p (w.get p y)
  zero := by
    intro p i
    change entry (w.get p p) i = 0
    rw [w.zero]
    fin_cases i <;> simp [entry]
  reserve := z.reserve
  scale := w.scale
  factor := w.factor
  charge := z.charge
  state := w.equiv
  cross := by
    intro d p y p' y' s δ H f P Q hp hy hp' hy' hf hP hd hs hm hsize hh
    obtain ⟨he,hq⟩ := w.connect p hp y hy
    obtain ⟨he',hq'⟩ := w.connect p' hp' y' hy'
    refine z.cross hg hp.1 hp'.1 hq hq' ?_ hP hd hs hm (hsize.trans hr) hh
    have hsub : K ⊆ insert (equilibrium γ) K := subset_insert _ _
    rw [he,he']
    cases d
    · exact ⟨grow_row hsub hf.1,hf.2⟩
    exact ⟨grow_row hsub hf.1,hf.2⟩

theorem Scale.comparison (hg : 1 < γ) (hk : IsCompact K)
    (z : Scale γ (insert (equilibrium γ) K) B g r κ T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ H : ℝ, 0 < H → H ≤ ρ →
      (∃ T : ℝ, 0 < T ∧ Comparison γ 1 1 H K T) ∧
      (∃ T : ℝ, 0 < T ∧ Comparison γ 4 6 H K T) := by
  obtain ⟨ρ,D,M,hρ,hr,⟨w⟩⟩ := coordinates hg hk z.positive
  exact (z.metric hg w hr).small_comparison hg hρ hk

end Glass.MixedGrid12
end

/-! Fix the weight and local radius once, independently of the
histories, the two meshes and the amount of auxiliary mass. -/
noncomputable section
open Set Real Filter
namespace Glass.MixedGrid12
open Interaction12 Evolution12

def Accurate (γ R B : ℝ) (K : Set Triple) :=
  ∀ i d p q p' q' α s δ, p ∈ K → 0 ≤ δ → |α| ≤ R → ‖q‖ ≤ R → ‖q'‖ ≤ R →
    PairFront γ δ K d p q p' q' i α s →
    ‖q'-(q-waveSlot i (orient d*α))‖ ≤ B* |α| *(link γ p q).demand (link γ p' q') i δ

theorem scale_exists {γ : ℝ} (hg : 1 < γ) {K : Set Triple} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) (hA : ∀ᶠ B : ℝ in atTop, Accurate γ R B K) :
    ∃ B g r κ T, Scale γ K B g r κ T := by
  obtain ⟨r₀,L,hr₀,_,hL⟩ := signed_endpoint_lip hg hK
  obtain ⟨B,hb,hb',hB⟩ := ((error_frame hg hK).and (hA.and (eventually_ge_atTop L))).exists
  have hB₀ : 0 < B := by linarith [hb.scale]
  let g := min 1 (1/(4*B))
  have hg₀ : 0 < g := by unfold g; positivity
  have hg₁ : g ≤ 1 := min_le_left _ _
  have hg₂ : 4*g*B ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*B)).mp
      (show g ≤ 1/(4*B) from min_le_right _ _)]
  let A := 250*(3*(B^2)^2)^4
  have hA₀ : 0 < A := by unfold A; positivity
  let κ := A/g
  have hκ : 0 < κ := by unfold κ; positivity
  let r := min (min R r₀) (min (min 1 (1/κ)) (min (g/B^4) (min (1/(8*B^2)) (3*g/(5*B)))))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ min (min R r₀) (min (min 1 (1/κ)) (min (g/B^4) (min (1/(8*B^2)) (3*g/(5*B))))) :=
    le_rfl
  simp only [le_min_iff] at hr'
  obtain ⟨⟨hr₁,hr₂⟩,⟨hr₃,hr₄⟩,hr₅,hr₆,hr₇⟩ := hr'
  let T := max A (3*(5*(B^3)^2+κ*B^3)/r)
  refine ⟨B,g,r,κ,T,hb,hg₀,hg₁,hg₂,hr,hr₃,?_,?_,?_,?_,hκ.le,?_,
    lt_max_of_lt_left hA₀,le_max_left _ _,?_,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hr₅
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hr₆
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hr₇
  · exact (div_le_iff₀ hg₀).mp (le_refl κ)
  · rw [mul_comm]
    exact (le_div_iff₀ hκ).mp hr₄
  · exact (div_le_iff₀ hr).mp (le_max_right _ _)
  · intro p hp p' hp' q q' hq hq'
    exact (hL p hp p' hp' q q' (hq.trans hr₂) (hq'.trans hr₂)).trans
      (mul_le_mul_of_nonneg_right hB (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  intro i d p q p' q' α s δ hp hd hα hq hq' hf
  exact hb' i d p q p' q' α s δ hp hd (hα.trans hr₁) (hq.trans hr₁) (hq'.trans hr₁) hf

theorem comparison_of_sharp {γ : ℝ} (hg : 1 < γ)
    (h : ∀ K : Set Triple, IsCompact K → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ B : ℝ in atTop, Accurate γ r B K) :
    SmallComparison γ := by
  intro K hk
  obtain ⟨r,hr,hB⟩ := h _ (hk.insert (equilibrium γ))
  obtain ⟨_,_,_,_,_,z⟩ := scale_exists hg (hk.insert _) hr hB
  exact z.comparison hg hk

end Glass.MixedGrid12
end

