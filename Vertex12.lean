import Merge12

/-! §5 (5.9). A main shock is measured at its actual slot. Surviving
trailer weights entering that slot form disjoint subsets of the next
population. We sum the negative variation using losses of initial
shocks and the full budget of later births. -/

noncomputable section
open Finset Real
namespace Glass.TrainMesh12.Passage
open New12 Initial12 Evolution12 Interaction12 Walk12 Walk12.Chain
open scoped Classical

variable {γ δ ε C L V η r c b : ℝ} {K : Set Point} {n m k : ℕ}
  {d : TrainData n c b} {U : Path} {M : ℝ → ℝ}
  (a : Passage d K γ δ ε C L V η r m U M)

def attached (v : ℕ) (i : a.p.walk.book.Key) : Prop :=
  a.p.walk.labels.birth i ≤ v ∧ a.p.walk.labels.loc v i = a.p.walk.labels.loc v a.mainKey
def modulus (v : ℕ) := atSite (a.x.b v) (a.p.walk.labels.loc v a.mainKey)
def drain (v : ℕ) := ∑ i with a.attached v i, a.p.walk.labels.drop v i

theorem modulus_sum {v : ℕ} (hv : v ≤ a.x.n) :
    a.modulus v = ∑ i with a.attached v i, a.p.walk.labels.weight i v := by
  unfold modulus
  rw [← show a.p.walk.labels.cohort.row v = atSite (a.x.b v) from
    a.p.walk.record.rows.read v hv]
  rw [Cohort.row]
  apply sum_congr
  · ext i
    simp only [mem_filter]
    rfl
  intros
  rfl

theorem modulus_zero : a.modulus 0 = size ((a.x.b 0).f a.q.main) := by
  have h0 : a.p.walk.labels.loc 0 a.mainKey = a.q.main.val :=
    (a.p.walk.key_data a.q.main).2
  simp [modulus,h0,atSite]

theorem modulus_bound {v : ℕ} (hv : v ≤ a.x.n) (ht : a.x.t v ≤ 2) :
    |a.modulus v-b| ≤ 2*r := by
  obtain ⟨l,hl,_,hw,_⟩ := a.motion.rows v hv ht
  simpa [modulus,mainKey,hl,atSite] using hw

theorem issued :
    (∑ i with a.p.walk.labels.birth i ≠ 0, a.p.walk.labels.amount i) ≤
      smallCost C (a.x.b 0) := by
  have small : 8*C*a.p.walk.labels.cohort.initial ≤ 1 := by
    rw [show a.p.walk.labels.cohort.initial = _ from a.p.walk.initial]; exact a.small
  have h : a.p.walk.labels.cohort.Budget a.p.walk.labels.cohort.rank C :=
    Births.budget (G := a.x.G) a.p.walk.book a.p.walk.routing a.p.walk.record.rows
      a.p.coeff.le (by rw [← a.p.walk.book.initial a.p.walk.routing]; exact small)
      (a.p.walk.cost a.p.selected)
  have he := a.p.walk.labels.new_total h
  rw [show a.p.walk.labels.cohort.initial = _ from a.p.walk.initial,
    show a.p.walk.labels.mobile = StartRow12.acoustic (a.x.b 0) from a.p.walk.mobile] at he
  exact he

def protectedOld (i : a.p.walk.book.Key) :=
  a.p.walk.labels.birth i = 0 ∧ a.p.walk.labels.dir i = -1 ∧
    3/2 < a.p.walk.path i 0 0

theorem attached_old (hη : η ≤ 1/4) {v : ℕ} (hv : v ≤ a.x.n) (ht : a.x.t v ≤ 2)
    {i : a.p.walk.book.Key} (hi : a.attached v i)
    (hb : a.p.walk.labels.birth i = 0) (hw : 0 < a.p.walk.labels.weight i v) :
    a.protectedOld i := by
  obtain ⟨l,hl,ho,_⟩ := a.motion.rows v hv ht
  obtain ⟨j,hj,hd,_⟩ := a.p.walk.front i v hv hi.1 hw
  have he : j = l := Fin.ext (hj.symm.trans (hi.2.trans hl))
  subst j
  have hdir := hd.trans ho
  have hf : a.p.walk.labels.kind i = 2 := by
    by_contra hn
    norm_num [Transfers.dir,hn] at hdir
  have hm : a.p.walk.labels.kind a.mainKey = 2 := by
    have hz := (a.p.walk.launch a.q.main).2.1.trans a.q.front_label
    by_contra hn
    unfold mainKey at hn
    norm_num [Transfers.dir,hn] at hz
  refine ⟨hb,hdir,?_⟩
  have hu := (a.p.walk.cone i hb hf v hv hw (le_refl _)).2
  have h₁ := (a.p.walk.cone _ a.motion.alive.1 hm v hv (a.motion.alive.2 _ hv ht) (le_refl _)).1
  have eq : a.p.walk.path i v (a.x.t v) = a.p.walk.path a.mainKey v (a.x.t v) := by
    simp only [Base.path,hi.2]
  have hx : 3-η ≤ a.p.walk.path a.mainKey 0 0 := by
    rw [mainKey,(a.p.walk.launch _).2.2]
    linarith only [(abs_le.mp a.q.front.2.2.2).1]
  linarith only [hη,hx,hu,h₁,eq,ht]

theorem terminal (hη : η ≤ 1/4) (cut : a.x.Cut k) :
    a.modulus k ≤ a.modulus 0 + rest (a.x.b 0) a.q.main + smallCost C (a.x.b 0) := by
  let P (i : a.p.walk.book.Key) := 1/2 < a.p.walk.path i 0 0
  have ho : (∑ i with a.p.walk.labels.birth i = 0 ∧ P i, a.p.walk.labels.amount i) ≤
      a.modulus 0 + rest (a.x.b 0) a.q.main := by
    rw [a.p.walk.sum_initial P a.p.walk.labels.amount,a.modulus_zero,rest,sum_filter]
    rw [← show (∑ i : Fin (a.x.b 0).m, if i = a.q.main then size ((a.x.b 0).f i) else 0) =
        size ((a.x.b 0).f a.q.main) by simp,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold P
    rw [(a.p.walk.launch _).1,(a.p.walk.launch _).2.2]
    have hn := (sizes ((a.x.b 0).f i)).1
    by_cases he : i = a.q.main <;> simp [he]
    split <;> simp [sizes]
  rw [a.modulus_sum cut.index]
  refine le_trans ?_ (add_le_add ho a.issued)
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hn := a.p.walk.labels.nonneg i
  have hle : a.p.walk.labels.weight i k ≤ a.p.walk.labels.amount i :=
    a.p.walk.labels.decreasing _ (Nat.zero_le _)
  by_cases hb : a.p.walk.labels.birth i = 0
  · by_cases hi : a.attached k i
    · rcases (a.p.walk.labels.nn i k).eq_or_lt with hz|hz
      · simp [hb,hi,← hz]; split <;> simp [hn]
      have hp : P i := (by norm_num : (1:ℝ)/2 < 3/2).trans
        (a.attached_old hη cut.index cut.time hi hb hz).2.2
      simpa [hb,hi,hp] using hle
    simp [hb,hi]; split <;> simp [hn]
  simp [hb]
  split <;> assumption

theorem drain_bound (hη : η ≤ 1/4) (cut : a.x.Cut k) :
    (∑ v ∈ range k, a.drain v) ≤ leakage C (a.x.b 0) + smallCost C (a.x.b 0) := by
  have hb := a.p.walk.protected_mass a.p.selected a.p.coeff.le a.small cut.index cut.time
    a.protectedOld a.p.walk.returned (fun i hi => ⟨hi.1,hi.2.1⟩)
    a.p.walk.return_data (fun i hi j hj => by linarith only [hi.2.2,hj.2.2])
  rw [a.p.walk.residual_eq,← sum_sub_distrib] at hb
  have late :
      (∑ i with a.p.walk.labels.birth i ≠ 0, (a.p.walk.labels.amount i - a.p.walk.labels.weight i k))
        ≤ smallCost C (a.x.b 0) :=
    (sum_le_sum fun i _ => sub_le_self _ (a.p.walk.labels.nn i k)).trans a.issued
  refine le_trans ?_ (add_le_add hb late)
  simp_rw [← a.p.walk.labels.drop_total]
  rw [sum_comm (s := univ.filter a.protectedOld),
    sum_comm (s := univ.filter (fun i => a.p.walk.labels.birth i ≠ 0)),← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have hl := (mem_range.mp hv).le
  rw [drain,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hz := a.p.walk.labels.drop_nn v i
  rcases hz.eq_or_lt with hs|hs
  · simp [← hs]
  by_cases hi : a.attached v i
  · by_cases hbi : a.p.walk.labels.birth i = 0
    · have hw := lt_of_le_of_lt (a.p.walk.labels.nn i (v+1)) (sub_pos.mp hs)
      have hp := a.attached_old hη (hl.trans cut.index) (Cut.before a.p.walk cut hl).2 hi hbi hw
      simp [hi,hbi,hp]
    simp [hi,hbi]
    split <;> linarith
  simp only [ite_eq_right hi]
  split_ifs <;> linarith

variable (A : a.p.walk.Marks k)

theorem newly_attached (cut : a.x.Cut k) (v : Fin k) :
    a.modulus v.val - a.drain v.val + a.added A v.val ≤ a.modulus (v.val+1) := by
  let old := univ.filter (a.attached v.val)
  let joiners := univ.filter (a.gets A v.val)
  let new := joiners.image a.tailKey
  let w (i : a.p.walk.book.Key) := a.p.walk.labels.weight i (v.val+1)
  have h₁ : a.modulus v.val - a.drain v.val = ∑ i ∈ old, w i := by
    rw [a.modulus_sum (v.isLt.le.trans cut.index),drain,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    exact sub_sub_cancel _ _
  have hno (i) (hi : i ∈ joiners) : a.gets A v.val i := (mem_filter.mp hi).2
  have hw (i) (hi : i ∈ joiners) : 0 < d.w i := by
    have hp := (hno i hi).1
    by_contra hn
    simp [Layout.retained,hn] at hp
  have inj : Set.InjOn a.tailKey ↑joiners := by
    intro i hi j hj he
    have e : a.q.index i = a.q.index j := Fin.ext (((a.p.walk.key_data _).2.symm.trans
      (congrArg a.p.walk.labels.start he)).trans (a.p.walk.key_data _).2)
    exact a.q.index_inj (hw _ hi) (hw _ hj) e
  have h₂ : a.added A v.val ≤ ∑ i ∈ new, w i := by
    rw [show new = joiners.image a.tailKey from rfl,sum_image inj]
    apply sum_le_sum
    intro i hi
    have he : a.q.retained A i = A.saved (a.q.index i) := by
      rw [Layout.retained,ite_eq_left (hw i hi)]
    exact (min_le_left _ _).trans (he.trans_le ((A.kept _).2.trans
      (a.p.walk.labels.decreasing _ v.isLt)))
  have dis : Disjoint old new := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    exact (hno _ hl).2.1 (mem_filter.mp hi).2.2
  rw [h₁,a.modulus_sum (Nat.le_trans v.isLt cut.index)]
  refine (add_le_add le_rfl h₂).trans ?_
  rw [← sum_union dis]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => a.p.walk.labels.nn i _)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨hb,he⟩ := (mem_filter.mp hi).2
    exact ⟨hb.trans (Nat.le_succ _),a.p.walk.same_later (Nat.le_succ _) hb
      (a.motion.alive.1.trans_le (Nat.zero_le _)) he⟩
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  exact ⟨(a.p.walk.key_data _).1.trans_le (Nat.zero_le _),(hno _ hl).2.2⟩

theorem vertex_balance (hη : η ≤ 1/4) (cut : a.x.Cut k) (hn : 0 < n) (hl : a.Local A) :
    (∑ v : Fin k, |a.modulus (v.val+1)-a.modulus v.val-a.added A v.val|) ≤
      L*b^2 + (1+L*b)*(∑ i,d.w i) + V - (∑ i, a.share A i) +
        2*leakage C (a.x.b 0) + 3*smallCost C (a.x.b 0) := by
  calc
    _ ≤ ∑ v : Fin k, ((a.modulus (v.val+1)-a.modulus v.val) -
        a.added A v.val + 2*a.drain v.val) := by
      apply sum_le_sum
      intro v _
      have hd : 0 ≤ a.drain v.val := sum_nonneg fun i _ => a.p.walk.labels.drop_nn _ _
      exact abs_le.mpr ⟨by linarith only [a.newly_attached A cut v],by linarith only [hd]⟩
    _ ≤ _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,a.added_total A hn hl,
        Fin.sum_univ_eq_sum_range (fun i => a.modulus (i+1)-a.modulus i),
        sum_range_sub,Fin.sum_univ_eq_sum_range a.drain]
      linarith only [a.terminal hη cut,a.q.sharp_extra,a.drain_bound hη cut]

def mainScale (L B C : ℝ) := 3*L + 21*B + 28*coeff C B

theorem errors {B : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hb : 0 < b) (hbc : b ≤ c)
    (hc : c ≤ 1) (hV : V ≤ B*(c*b)) (hη : η ≤ 1/4)
    (cut : a.x.Cut k) (hn : 0 < n) (hl : a.Local A) :
    (∑ v : Fin k, |a.modulus (v.val+1)-a.modulus v.val-a.added A v.val|) ≤
      mainScale L B C*c*b ∧
    (∑ i, |Gain12.mass (a.edgeCell A hn) (fun v => a.added A v.val) i-d.w i|) ≤
      mainScale L B C*c*b := by
  have hη' : η ≤ 1/2 := by linarith only [hη]
  have hC := a.p.coeff.le
  have hmass : mass (a.x.b 0) ≤ 8*b+V := by
    rw [← a.p.walk.initial,a.p.stock]; exact a.mass_le
  have hpos := hb.trans_le hbc
  have hq : 8*C*(8*b+V)^2 ≤ coeff C B*c*b := by
    have hn₀ : 0 ≤ mass (a.x.b 0) := sum_nonneg fun _ _ => (sizes _).1
    have hm : 8*b+V ≤ (8+B)*b := by
      linarith only [hV,mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb.le hc) hB]
    have hsq := pow_le_pow_left₀ (hn₀.trans hmass) hm 2
    rw [mul_pow] at hsq
    have he := hsq.trans (mul_le_mul_of_nonneg_left (show b^2 ≤ c*b by
      rw [sq]; exact mul_le_mul_of_nonneg_right hbc hb.le) (sq_nonneg _))
    unfold coeff
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8*C)).trans_eq (by ring)
  have hL' : L*b^2 ≤ L*c*b := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbc hL) hb.le
  have ht : √c ≤ 1 := Real.sqrt_le_one.mpr hc
  have hL₁ : L*b*(√c*b) ≤ L*c*b := by
    have he := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb.le ht)
      (mul_nonneg hL hb.le)
    linarith only [he,hL']
  have hL₂ := (mul_le_mul_of_nonneg_left d.total (mul_nonneg hL hb.le)).trans hL₁
  have hu := a.q.retained_bound A cut.index cut.time a.p.selected hC a.small hmass hη' hL hb.le
  have hw := a.share_error A
  have hm : (∑ i,d.w i) - ∑ i,a.share A i ≤ ∑ i, |a.share A i-d.w i| := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun i _ => by rw [abs_sub_comm]; exact le_abs_self _
  have h₁ := (a.q.budgets hη' (D := 0) le_rfl hC hmass).1
  have h₂ : 3*smallCost C (a.x.b 0) ≤ leakage C (a.x.b 0) := by
    unfold leakage smallCost
    have hp : 0 ≤ residual (a.x.b 0) := sum_nonneg fun i _ => (sizes _).1
    linarith only [hp]
  unfold mainScale
  constructor
  · linarith only [a.vertex_balance A hη cut hn hl,hu,hw,hm,hq,hL',hL₁,hL₂,hV,h₁,h₂]
  simp_rw [a.added_by_cell A hn hl]
  have hp : 0 ≤ coeff C B := by unfold coeff; positivity
  linarith only [hu,hw,hq,hL₁,hV,show 0 ≤ L*c*b by positivity,
    show 0 ≤ B*c*b by positivity,show 0 ≤ coeff C B*c*b by positivity]

theorem added_le (hn : 0 < n) (hl : a.Local A) :
    (∑ v : Fin k, a.added A v.val) ≤ √c*b := by
  rw [a.added_total A hn hl]
  exact (sum_le_sum fun i _ => min_le_right (a.q.retained A i) (d.w i)).trans d.total

def mainSteps (k : ℕ) :=
  Gain12.steps (fun v : Fin k => a.atVertex v.val)
    (fun v => jump γ (a.modulus (v.val+1)) - jump γ (a.modulus v.val))

/-- The actual (5.9) sum, including unchanged rows and simultaneous
interactions. The constant is independent of the mesh and the number
of events. -/
theorem vertex_error {B R : ℝ} (hg : 1 < γ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : 0 < b) (hb' : b ≤ 1/4) (hbc : b ≤ c) (hc : c ≤ 1)
    (hV : V ≤ B*(c*b)) (hη : η ≤ 1/4)
    (cut : a.x.Cut k) (hn : 0 < n) (hl : a.Local A)
    (hr : r = R*√c*b) (hR : 0 ≤ R) (hR' : 2*R*√c ≤ 1/2) :
    (∑ v : Fin k, |jump γ (a.modulus (v.val+1)) - jump γ (a.modulus v.val) -
        deriv (jump γ) b * a.added A v.val|) ≤
      8*shockCoeff γ*(mainScale L B C + 2*R)*c*b^3 := by
  have hq : 0 ≤ 2*R*√c := by positivity
  have he (v) (hv : v ≤ k) : |a.modulus v-b| ≤ 2*R*√c*b :=
    (a.modulus_bound (hv.trans cut.index) (Cut.before a.p.walk cut hv).2).trans_eq
      (by rw [hr]; ring)
  have hm := (a.errors A hB hL hb hbc hc hV hη cut hn hl).1
  have ha := shockCoeff_pos hg
  have hc' := (hb.trans_le hbc).le
  calc
    _ ≤ ∑ v : Fin k, 8*shockCoeff γ*b^2*
        (|a.modulus (v.val+1)-a.modulus v.val-a.added A v.val| + 2*R*√c*a.added A v.val) :=
      sum_le_sum fun v _ => Gain12.vertex_error hg hb hb' hq hR' (a.added_nn _ _)
        (he _ v.isLt.le) (he _ v.isLt)
    _ ≤ 8*shockCoeff γ*b^2*(mainScale L B C*c*b + 2*R*√c*(√c*b)) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add hm
        (mul_le_mul_of_nonneg_left (a.added_le A hn hl) hq)) (by positivity)
    _ = _ := by
      rw [← mul_assoc (2*R*√c),mul_assoc (2*R) (√c) (√c),Real.mul_self_sqrt hc']
      ring

open Set Filter MeasureTheory
/-- Interface for (5.10). Only the spatial variation of the remainder
is required here. No extra hypothesis on main-shock event masses. -/
theorem main_data {B R J : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1)
    (hV : V ≤ B*(c*b)) (hη : η ≤ 1/4)
    (cut : a.x.Cut k) (hn : 0 < n) (hl : a.Local A)
    (hr : r = R*√c*b) (hJ : mainScale L B C ≤ J) (hJ' : 2*R ≤ J)
    {f g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Ioo 0 1))
    (he : f =ᵐ[volume.restrict (Set.Ioo 0 1)] (fun x => g x + a.mainSteps k x))
    (ht : (eVariationOn g (Set.Ioo 0 1)).toReal ≤ J*c*b^3) :
    Gain12.MainData n f γ J c b d.w := by
  have h₀ := hb.trans_le hbc
  have hx (v) (hv : v ≤ k) : |a.modulus v-b| ≤ J*√c*b := by
    refine (a.modulus_bound (hv.trans cut.index) (Cut.before a.p.walk cut hv).2).trans ?_
    rw [hr,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ' (sqrt_nonneg c)) hb.le
  have hm := a.errors A hB hL hb hbc hc hV hη cut hn hl
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ h₀.le) hb.le
  exact ⟨Fin k,inferInstance,a.edgeCell A hn,(fun v => a.atVertex v.val),
    (fun v => a.modulus v.val),(fun v => a.modulus (v.val+1)),
    (fun v => a.added A v.val),g,a.localized A hn hl,hg,he,ht,
    (fun v => ⟨hx _ v.isLt.le,hx _ v.isLt,a.added_nn _ _⟩),
    a.added_le A hn hl,hm.1.trans hu,hm.2.trans hu⟩

end Glass.TrainMesh12.Passage

