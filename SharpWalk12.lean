import Gap12
import Finish12

/-! Every positive-duration slab satisfies the strict quarter-gap
condition. We retain the chain including the zero-duration rows. -/

noncomputable section
namespace Glass.Walk12.Chain
open New12 New12.Births Initial12 Interaction12 Evolution12 Refine12 Respeed12 Thin12 StartRow12
variable {γ δ ε C D X M A V e ρ v : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
  {b : SlabData} {f : Profile}

def Guarded (x : Chain) (γ : ℝ) : Prop :=
  ∀ k ≤ x.n, Gap12.Clean (x.b k) (x.t (k+1)) ∧
    (x.t k < x.t (k+1) → Gap12.Sharp γ (x.b k))

theorem Guarded.add (g : x.Guarded γ) (y : Add x) (hc : Gap12.Clean y.b y.t)
    (hs : x.t (x.n+1) < y.t → Gap12.Sharp γ y.b) :
    y.seq.Guarded γ := by
  intro k hk
  change k ≤ x.n+1 at hk
  rcases hk.eq_or_lt with rfl|hk
  · simpa [Add.seq] using And.intro hc hs
  simpa [Add.seq,hk.ne,show k ≠ x.n+2 by omega] using g k (by omega)

/-- The extra factor two accounts for the replacement row before
its new global stock bound is available. -/
theorem guarded_prolong (H : Box γ D ε K) (hK : IsCompact K) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ Gap γ ρ ∧ 2*(D+1)*ρ ≤ D*ε ∧
    ∀ {x : Chain} {δ X : ℝ} {B m : ℕ}
      (h : x.Base γ δ ε C X K B), h.Selected m → x.Guarded γ →
      0 < δ → 2*cap ε (δ/4)+2 ≤ B →
      8*C*(h.book.track h.routing).cohort.initial ≤ 1 →
      2*(h.book.track h.routing).cohort.initial ≤ ρ →
      x.t (x.n+1) < 8 →
      ∃ (y : Add x) (v : y.Valid γ δ ε C K B), (v.base h).Selected m ∧ y.seq.Guarded γ := by
  obtain ⟨r,C,hr,hC,go⟩ := Thin12.continuation H hK
  have hD := H.lip.1
  have hε := H.small
  obtain ⟨a,ha,hgap⟩ := Gap12.radius H.gas
  let ρ := min (min r (D*ε/(2*(D+1)))) (a/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr₁ : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂ : 2*(D+1)*ρ ≤ D*ε := (le_div_iff₀' (by positivity : 0 < 2*(D+1))).mp
    ((min_le_left _ _).trans (min_le_right _ _))
  have hr₃ : 2*ρ ≤ a := (le_div_iff₀' (by norm_num : 0 < (2:ℝ))).mp (min_le_right _ _)
  refine ⟨ρ,C,hρ,hC,fun q S d hd hz =>
    hgap q S d hd (hz.trans (by linarith only [hρ,hr₃])),hr₂,?_⟩
  intro x δ X B m h sel guard hd hB hs hz ht
  have hg := h.rows x.n le_rfl
  obtain ⟨i,j,hi⟩ := hg.meet ht
  let flag := decide (m ≤ Add.nextOrder h i.val)
  obtain ⟨e⟩ := go h.record (h.policy sel hd) hd hs (hz.trans hr₁)
    (h.cost sel) h.fine h.follow hi flag
  have hm := h.control sel hC.le hd hs
  have hcm : C*mass (x.b x.n) ≤ 1/4 := by
    linarith only [mul_le_mul_of_nonneg_left hm hC.le,hs]
  have hdm : (D+1)*(2*mass (x.b x.n)) ≤ D*ε := by
    have hi' := mul_le_mul_of_nonneg_left (hm.trans hz) (by positivity : 0 ≤ 2*(D+1))
    linarith only [hi',hr₂]
  have hsmall := (mul_le_mul_of_nonneg_left (hm.trans hz) zero_le_two).trans hr₃
  obtain ⟨c,t,hct,hclean,hsharp⟩ := Gap12.successor e H hgap hd hg.tails.1 hg.tails.2
    (hcm.trans (by norm_num)) hdm hsmall ht hg.binary (guard x.n le_rfl).1
  have localSize (l : Fin (x.b x.n).m) :
      C*size ((x.b x.n).f l) ≤ 1/4 := by
    apply le_trans _ hcm
    apply mul_le_mul_of_nonneg_left _ hC.le
    unfold mass
    exact Finset.single_le_sum (fun k _ => (hg.legal k).2.2.2.le) (Finset.mem_univ _)
  let y : Add x := ⟨t,c,splice hi hg.legal e.U.F,
    fun q => if q < (x.b x.n).m then e.parts.rate q else 0,
    i.val,e.parts.born,flag⟩
  have hv : y.Valid γ δ ε C K B :=
    ⟨hct.row,e.born_nn,e.born_support hd hε hB,
      hct.edge ((localSize i).trans_lt (by norm_num)) ((localSize j).trans_lt (by norm_num))⟩
  exact ⟨y,hv,hv.selected h sel decide_eq_true_iff,guard.add y hclean hsharp⟩

theorem guarded_terminate (hs : Start γ δ X K b v)
    (hc : Gap12.Clean b v) (hg : Gap12.Sharp γ b) (hb : b.m ≤ B)
    (hd : 0 < δ)
    (step : ∀ (x : Chain) (h : x.Base γ δ ε C X K B), x.b 0 = b → h.Selected m →
      x.Guarded γ → x.t (x.n+1) < 8 → ∃ (y : Add x) (v : y.Valid γ δ ε C K B), (v.base h).Selected m ∧ y.seq.Guarded γ) :
    ∃ (x : Chain) (h : x.Base γ δ ε C X K B), x.b 0 = b ∧ h.Selected m ∧ x.Guarded γ ∧
      x.t (x.n+1) = 8 := by
  by_contra bad
  have grow (n : ℕ) : ∃ (x : Chain) (h : x.Base γ δ ε C X K B),
      x.b 0 = b ∧ h.Selected m ∧ x.Guarded γ ∧ x.n = n := by
    induction n with
    | zero =>
      refine ⟨_,base_start hs hb,rfl,fun k hk => (Nat.not_lt_zero k hk).elim,?_,rfl⟩
      intro k hk
      have he : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact ⟨hc,fun _ => hg⟩
    | succ n ih =>
      obtain ⟨y,h,he,hsel,hg',hny⟩ := ih
      have ht : y.t (y.n+1) < 8 :=
        lt_of_le_of_ne (h.rows _ le_rfl).stop (fun h₁ => bad ⟨y,h,he,hsel,hg',h₁⟩)
      obtain ⟨a,ha,hv,hguard⟩ := step y h he hsel hg' ht
      exact ⟨a.seq,ha.base h,by simp [Add.seq,he],hv,hguard,congrArg Nat.succ hny⟩
  let J := B*(m+1+1)
  let L := (MeetingOrder.markerBound J J (m+1))^2
  obtain ⟨x,h,_,hsel,_,hn⟩ := grow (L+1)
  have H : x.n ≤ L :=
    (h.book.track h.routing).cohort.trace.count (h.record.finite (h.policy hsel hd))
  exact (Nat.not_succ_le_self L) (by omega)


/-- The first front strengths, signs, order and coordinates are kept.
Only initial velocities and the duration of the first flight can change. -/
private theorem refresh (H : Box γ D ε K) (hg : Gap γ ρ) (hd : 0 < δ)
    (hs : Start γ δ X K b v) (hm : (D+1)*mass b ≤ D*ε) (hρ : mass b ≤ ρ) :
    ∃ (u : Fin b.m → ℝ) (r : ℝ), Start γ δ X K (restart b 0 u) r ∧
      Gap12.Sharp γ (restart b 0 u) ∧ Gap12.Clean (restart b 0 u) r := by
  have hstart := hs.clear 0 ⟨le_rfl,hs.time⟩
  obtain ⟨u,r,hlegal,hsharp,_,hr,hr',hend,hclear,hbin,hclean,hinc⟩ :=
    Gap12.relaunch H hg hd hd hs.legal hs.tails.1 hm hρ (by norm_num : (0:ℝ) < 8)
      hs.faces.1 (fun _ _ hij he => ((hstart hij).ne he).elim) (Gap12.clean_strict hstart)
  refine ⟨u,r,?_,hsharp,hclean⟩
  refine ⟨hr,hr',hlegal,hs.tails,⟨by rw [restart_eq]; exact hs.faces.1,hend⟩,
    hbin,hinc,?_,hs.fine,hs.physical,?_⟩
  · rw [restart_eq]
    exact hs.window
  intro y hy
  rcases hy.1.eq_or_lt with hy'|hy'
  · rwa [← hy',restart_eq]
  exact hclear y ⟨hy',hy.2⟩

structure Complete (x : Chain) (γ δ ε C X : ℝ) (K : Set Point)
    (B m : ℕ) (b : SlabData) : Prop where
  walk : x.Base γ δ ε C X K B
  selected : walk.Selected m
  guards : x.Guarded γ
  endtime : x.t (x.n+1) = 8
  first : ∃ u, x.b 0 = restart b 0 u
  coeff : 0 < C
  mesh : 0 < δ
  small : 8*C*mass b ≤ 1

theorem guarded_walk (H : Box γ D ε K) (hK : IsCompact K) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ {δ X v : ℝ} {b : SlabData} (m : ℕ), 0 < δ → Start γ δ X K b v →
      8*C*mass b ≤ 1 → 2*mass b ≤ ρ →
      ∃ x : Chain, x.Complete γ δ ε C X K (max b.m (2*cap ε (δ/4)+2)) m b := by
  obtain ⟨ρ,C,hr,hC,hg,hD,go⟩ := guarded_prolong H hK
  refine ⟨ρ,C,hr,hC,?_⟩
  intro δ X v b m hd hs hsmall hρ
  let B := max b.m (2*cap ε (δ/4)+2)
  have hmass : mass b ≤ ρ := by linarith only [hρ,hr]
  have hm : (D+1)*mass b ≤ D*ε := by
    have hd' := H.lip.1
    linarith only [hD,mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ D+1),
      mul_pos (show 0 < D+1 by positivity) hr]
  obtain ⟨u,r,hu,hsharp,hclean⟩ := refresh H hg hd hs hm hmass
  have step (x : Chain) (h : x.Base γ δ ε C X K B) (eq : x.b 0 = restart b 0 u)
      (sel : h.Selected m) (g : x.Guarded γ) (ht : x.t (x.n+1) < 8) :
      ∃ (y : Add x) (w : y.Valid γ δ ε C K B), (w.base h).Selected m ∧ y.seq.Guarded γ := by
    exact go h sel g hd (le_max_right _ _) (by rw [h.initial,eq]; exact hsmall)
      (by rw [h.initial,eq]; exact hρ) ht
  obtain ⟨x,h,eq,sel,g,hend⟩ :=
    guarded_terminate hu hclean hsharp (le_max_left b.m _) hd step
  exact ⟨x,h,sel,g,hend,⟨u,eq⟩,hC,hd,hsmall⟩

namespace Complete
variable (p : x.Complete γ δ ε C X K B m b)
include p in
theorem profile : slabProfile γ (x.b 0) 0 = slabProfile γ b 0 := by
  obtain ⟨u,hu⟩ := p.first
  rw [hu,restart_profile]

theorem stock : (p.walk.book.track p.walk.routing).cohort.initial = mass b := by
  obtain ⟨u,hu⟩ := p.first
  rw [p.walk.initial,hu]
  rfl

theorem acoustic_eq : (p.walk.book.track p.walk.routing).mobile = acoustic b := by
  obtain ⟨u,hu⟩ := p.first
  rw [p.walk.mobile,hu]
  rfl

theorem limit :
    8*C*(∑ j ∈ Finset.Ico (p.walk.book.first 0) (p.walk.book.first 0+B),
      p.walk.book.fund 0 j) ≤ 1 := by
  rw [← p.walk.book.initial p.walk.routing,p.stock]
  exact p.small

def run : Run x.G (Cohort.Label p.walk.book.Key x.n) γ X δ C 2 K m :=
  p.walk.record.rows.run (budget (G := x.G) p.walk.book p.walk.routing
    p.walk.record.rows p.coeff.le p.limit (p.walk.cost p.selected))
    (p.walk.policy p.selected p.mesh).cut

theorem initial (hM : 2*mass b ≤ M) (hA : 4*acoustic b ≤ A)
    (hV : (D+1+C)*(2*mass b) ≤ V) : p.run.Initial D A V M := by
  have he : p.run.total = 2*mass b :=
    (congrArg (fun a : ℝ => 2*a) (p.walk.book.track p.walk.routing).cohort.stock).trans
      (congrArg (fun a : ℝ => 2*a) p.stock)
  have ha : p.run.tr.order.moving p.run.w 0 = acoustic b :=
    ((p.walk.book.track p.walk.routing).cohort.selected
      (fun i => (p.walk.book.track p.walk.routing).birth i ≤ 0 ∧
        (p.walk.book.track p.walk.routing).kind i ≠ 1)).trans p.acoustic_eq
  unfold Run.Initial
  rw [he,ha]
  exact ⟨hM,hA,hV⟩

include p in
theorem resolved (hM : 2*mass b ≤ M) (hA : 4*acoustic b ≤ A)
    (hV : (D+1+C)*(2*mass b) ≤ V) (he : l1 X (slabProfile γ b 0) f ≤ e) :
    Resolved γ X δ M 2 A V D K m f e :=
  ⟨x.G,_,inferInstance,inferInstance,C,p.run,p.endtime,p.initial hM hA hV,
    by change l1 X (slabProfile γ (x.b 0) 0) f ≤ e; rw [p.profile]; exact he⟩

open MeasureTheory Filter
include p in
theorem sharp_ae :
    ∀ᵐ t : ℝ, ∀ k ≤ x.n, t ∈ Set.Icc (x.t k) (x.t (k+1)) → Gap12.Sharp γ (x.b k) := by
  have hz : ∀ᵐ t : ℝ, t ∉ Set.range x.t :=
    ae_iff.mpr (by simpa [Set.range] using (Set.countable_range x.t).measure_zero volume)
  filter_upwards [hz] with t ht k hk htk
  exact (p.guards k hk).2 ((lt_of_le_of_ne htk.1 (fun he => ht ⟨k,he⟩)).trans_le htk.2)

theorem tracked (hg : 1 < γ) (hD : WaveConstant γ D K)
    (hM : 2*mass b ≤ M) (hA : 4*acoustic b ≤ A) (hV : (D+1+C)*(2*mass b) ≤ V) :
    ∃ F : Path, F 0 = slabProfile γ b 0 ∧
      x.G.Evolves γ δ M ((1/2:ℝ)^(m+1)*M) 2 K (reference γ) F ∧
      x.G.LabelHistory12 p.run.tr.order p.run.w γ X C A V := by
  have hi := p.initial hM hA hV
  have haux : p.run.aux ≤ (1/2:ℝ)^(m+1)*M :=
    mul_le_mul_of_nonneg_left hi.1 (by positivity)
  obtain ⟨F,hF,he⟩ := p.run.evolves p.endtime hg p.mesh.le hi.1 haux
  exact ⟨F,hF.trans p.profile,he,p.run.labels hD hi⟩

end Complete
end Glass.Walk12.Chain

