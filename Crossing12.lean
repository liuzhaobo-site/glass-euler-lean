import Restart12
import Evolution12
import SpeedBand12

/-! Finite graph sections of a front history. We extend the graph by
constant tails and assign points on slab faces to the later slab. -/
noncomputable section
open Real Filter MeasureTheory Set
namespace Glass.Evolution12.Run
open New12
variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ b δ C S D A V M : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
  {r : Run G ι γ 1 δ C S K m} {u : Path} {a : SlabData}

def clip (x : ℝ) := max 0 (min x 1)
def wall (γ b x : ℝ) := 6+(1-clip x)/chi γ b

private theorem chi_lb (hg : 1 < γ) (hb : 0 < b) : 1+b/4 ≤ chi γ b := by
    have h := logChi_inverse_lip hg hb.le le_rfl
    have h₀ : 1 ≤ chi γ b := by
      have he := mul_nonneg (show 0 ≤ 1-alpha γ by linarith [(alpha_bounds hg).2])
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hb.le))
      nlinarith only [he,chi_sq hg b,chi_pos hg b]
    rw [chi_zero,log_one,sub_zero,sub_zero,abs_of_pos hb,abs_of_nonneg (log_nonneg h₀)] at h
    linarith only [h,log_le_sub_one_of_pos (chi_pos hg b)]

theorem wall_bounds (hg : 1 < γ) (hb : 0 < b) (x : ℝ) :
    6 ≤ wall γ b x ∧ wall γ b x ≤ 7 := by
  have ha := (alpha_bounds hg).2
  have h : 1 ≤ chi γ b := by
    have he := mul_nonneg (show 0 ≤ 1-alpha γ by linarith)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hb.le))
    nlinarith only [he,chi_sq hg b,chi_pos hg b]
  have hc : clip x ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have hz : 0 ≤ clip x := le_max_left _ _
  unfold wall
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hc) (chi_pos hg _).le)
  · have : (1-clip x)/chi γ b ≤ 1 := (div_le_iff₀ (chi_pos hg _)).mpr (by linarith)
    linarith

theorem wall_anti (hg : 1 < γ) (b : ℝ) : Antitone (wall γ b) := by
  intro x y h
  have hx : clip x ≤ clip y := max_le_max le_rfl (min_le_min h le_rfl)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_left hx _) (chi_pos hg _).le)

/-- The perturbation and state bounds imply a quantitative speed gap for
all waves, including nonphysical fronts. -/
theorem speed_gap (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1)
    (hδ : δ ≤ b/64) (hv : V ≤ b/64) {p q : ℝ × ℝ × ℝ} {s : ℝ} {f : SliceFront}
    (ha : f.OnRow γ δ S K p q s) (hs : SignedMotion f s) (hf : f.Small γ V) :
    -chi γ b + b/8 ≤ s := by
  have hχ := chi_lb hg hb
  have h₀ : -chi γ b + b/8 ≤ 0 := by linarith
  cases f with
  | auxiliary e => exact h₀.trans hs
  | wave z i σ =>
    obtain ⟨rfl,_,_,_,_,h⟩ := ha
    obtain ⟨hq,hS,hσ⟩ := hf
    fin_cases i
    · change (if σ ≤ 0 ∨ (0:Fin 3) = 1 then
        |s - rowShockSpeed γ 0 σ z| ≤ δ else _) at h
      have H := front_speed_error (m := -σ) (v := -s) (b := 0) hg (by norm_num)
        (show b/64 ≤ 1/16 by linarith) (hq.trans hv) (hS.trans hv)
      by_cases hw : σ ≤ 0
      · simp [hw,rowShockSpeed] at h
        have he := H (by rw [sub_zero,abs_neg]; linarith) (by
          rw [show -s - acousticC γ z.1 z.2.2 * chi γ (-σ) =
              -(s + acousticC γ z.1 z.2.2 * chi γ (-σ)) by ring,abs_neg]
          exact h.trans hδ)
        rw [chi_zero] at he
        linarith [(abs_le.mp he).2]
      · simp [hw] at h
        have hx := (h.2.1 (lt_of_not_ge hw)).1
        simp [fanSpeed] at hx
        have he := front_speed_error (v := acousticC γ z.1 z.2.2) (b := 0) (m := 0) hg
          (by norm_num) (show b/64 ≤ 1/16 by linarith) (hq.trans hv) (hS.trans hv)
          (by simp; positivity) (by simp; positivity)
        rw [chi_zero] at he
        linarith [(abs_le.mp he).2]
    · change s = 0 at hs
      exact h₀.trans_eq hs.symm
    · exact h₀.trans hs

def Fast (_r : Run G ι γ 1 δ C S K m) (b : ℝ) : Prop :=
  ∀ k ≤ G.N, ∀ j : Fin (G.b k).m, -chi γ b + b/8 ≤ (G.b k).s j

theorem fast (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1)
    (hδ : δ ≤ b/64) (hv : V ≤ b/64) (hD : WaveConstant γ D K) (h : r.Initial D A V M) :
    r.Fast b := by
  intro k hk j
  exact speed_gap hg hb hb' hδ hv (r.accuracy k hk j) (r.speed k hk j).2.1
    ((r.labels hD h).states k hk j)

private theorem clip_inc {x y : ℝ} (h : x ≤ y) : clip y - clip x ≤ y-x := by
  unfold clip
  simp only [max_def,min_def]
  split_ifs <;> linarith

private theorem progress (hg : 1 < γ) (hb : 0 < b)
    {x y s t : ℝ} (ht : s ≤ t) (hy : (t-s)*(-chi γ b + b/8) ≤ y-x) :
    b/8*(t-s) ≤ chi γ b * ((t-wall γ b y)-(s-wall γ b x)) := by
  have hχ := chi_pos hg b
  have he : chi γ b * ((t-wall γ b y)-(s-wall γ b x)) =
      (t-s)*chi γ b + (clip y-clip x) := by
    unfold wall
    field_simp
    ring
  rw [he]
  rcases le_total y x with h|h
  · linarith only [hy,clip_inc h]
  · have h₁ : clip x ≤ clip y := max_le_max le_rfl (min_le_min h le_rfl)
    have h₂ : b/8 ≤ chi γ b := by
      linarith only [chi_lb hg hb,hb]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht)]


theorem Fast.shift (h : r.Fast b) {i : ι} {n k : ℕ}
    (hn : n ≤ k) (hk : k ≤ G.N) (ha : r.tr.birth i ≤ n) (hd : k < r.tr.death i)
    {s t : ℝ} (hs : s ∈ Icc (G.t n) (G.t (n+1))) (ht : G.t k ≤ t)
    (hst : s ≤ t) :
    (t-s)*(-chi γ b + b/8) ≤
      G.position k t (r.tr.order.pos k i)-G.position n s (r.tr.order.pos n i) := by
  induction k,hn using Nat.le_induction generalizing t with
  | base =>
    have hv := r.valid n hk i ha hd
    have hs' : -chi γ b + b/8 ≤ G.velocity n (r.tr.order.pos n i) := by
      simpa [FrontHistory.velocity,hv] using h n hk ⟨_,hv⟩
    rw [G.position_eq n t s]
    linarith only [mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hst)]
  | succ k hnk ih =>
    have h₁ : G.t k ≤ G.t (k+1) :=
      r.time (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
    have h₂ := hs.2.trans (r.time (mem_Iic.mpr (by omega))
      (mem_Iic.mpr (by omega : k+1 ≤ G.N+1)) (by omega))
    have he := ih (by omega) (by omega) h₁ h₂
    have hv := r.valid (k+1) hk i (by omega) hd
    have hs' : -chi γ b + b/8 ≤ G.velocity (k+1) (r.tr.order.pos (k+1) i) := by
      simpa [FrontHistory.velocity,hv] using h (k+1) hk ⟨_,hv⟩
    rw [G.position_eq (k+1) t (G.t (k+1)),r.follow (k := k) (by omega) i (by omega) hd]
    linarith only [he,mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr ht)]

/-- An individual transported label cannot meet the graph in two slabs,
even if some intervening interactions have zero duration. -/
theorem Fast.once (h : r.Fast b) (hg : 1 < γ) (hb : 0 < b)
    {i : ι} {n k : ℕ} (hn : n < k) (hk : k ≤ G.N)
    (ha : r.tr.birth i ≤ n) (hd : k < r.tr.death i)
    {s t : ℝ} (hs : s ∈ Ico (G.t n) (G.t (n+1))) (ht : G.t k ≤ t)
    (he : s = wall γ b (G.position n s (r.tr.order.pos n i)))
    (he' : t = wall γ b (G.position k t (r.tr.order.pos k i))) : False := by
  have hst := hs.2.trans_le ((r.time (mem_Iic.mpr (by omega))
    (mem_Iic.mpr (by omega)) hn).trans ht)
  have hx := h.shift hn.le hk ha hd (Ico_subset_Icc_self hs) ht hst.le
  have hy := progress hg hb hst.le hx
  rw [← he,← he',sub_self,sub_self,sub_zero,mul_zero] at hy
  exact (not_lt.mpr hy) (mul_pos (by positivity) (sub_pos.mpr hst))

structure Origin (G : FrontHistory) (γ b : ℝ) where
  k : ℕ
  j : Fin (G.b k).m
  valid : k ≤ G.N
  t : ℝ
  time : t ∈ Ico (G.t k) (G.t (k+1))
  onGraph : t = wall γ b (slabPos (G.b k) t j)

def Origin.x (z : Origin G γ b) := slabPos (G.b z.k) z.t z.j
def Origin.labels (z : Origin G γ b) (r : Run G ι γ 1 δ C S K m) := r.occ z.k z.j.val

theorem Origin.pos (z : Origin G γ b) {i : ι} (hi : i ∈ z.labels r) :
    G.position z.k z.t (r.tr.order.pos z.k i) = z.x := by
  rw [(r.mem_occ.mp hi).2.2]
  simp [FrontHistory.position,z.j.isLt,Origin.x]

theorem Origin.separate (z y : Origin G γ b) (h : r.Fast b) (hg : 1 < γ) (hb : 0 < b)
    (hs : z.k < y.k ∨ z.k = y.k ∧ z.j.val ≠ y.j.val) :
    Disjoint (z.labels r) (y.labels r) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨h₁,h₂,h₃⟩ := r.mem_occ.mp hi
  obtain ⟨h₄,h₅,h₆⟩ := r.mem_occ.mp hj
  rcases hs with hs|⟨hs,hs'⟩
  · exact h.once hg hb hs y.valid h₁ h₅ z.time y.time.1
      (by rw [z.pos hi]; exact z.onGraph) (by rw [y.pos hj]; exact y.onGraph)
  exact hs' (h₃.symm.trans ((congrArg (fun k => r.tr.order.pos k i) hs).trans h₆))


def Origin.front (z : Origin G γ b) := (G.b z.k).f z.j
def Origin.speed (z : Origin G γ b) := (G.b z.k).s z.j
def Origin.left (z : Origin G γ b) := (G.b z.k).p z.j.val
def Origin.right (z : Origin G γ b) := (G.b z.k).p (z.j.val+1)

structure Part (G : FrontHistory) (γ b : ℝ) (a : SlabData) where
  src : Fin a.m → Origin G γ b
  ordered : Monotone (slabPos a 6)
  sort : ∀ i j, i < j → (src j).k < (src i).k ∨
    (src j).k = (src i).k ∧ (src i).j.val < (src j).j.val
  pos : ∀ i, slabPos a 6 i = (src i).x
  front : ∀ i, a.f i = (src i).front
  speed : ∀ i, a.s i = (src i).speed
  left : ∀ i, a.p i.val = (src i).left
  right : ∀ i, a.p (i.val+1) = (src i).right

namespace Part
variable (P : Part G γ b a)
include P

theorem once (hg : 1 < γ) (hb : 0 < b) (hf : r.Fast b) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin a.m))) (fun i => (P.src i).labels r) := by
  have h (i j : Fin a.m) (he : i < j) : Disjoint ((P.src j).labels r) ((P.src i).labels r) :=
    (P.src j).separate (P.src i) hf hg hb ((P.sort i j he).imp_right
      (fun hp => ⟨hp.1,hp.2.ne'⟩))
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact (h i j h').symm
  · exact h j i h'

theorem mass (hg : 1 < γ) (hb : 0 < b) (hf : r.Fast b) :
    (∑ i, size (a.f i)) ≤ r.total ∧ (∑ i, (a.f i).extra) ≤ r.aux := by
  obtain ⟨ht,ha⟩ := r.tr.order.cutoff_mass r.w r.gen r.nonneg r.coeff r.small r.born r.zero
    r.cost r.growth
  have hd := P.once hg hb hf
  have he (i) : size (a.f i) = ∑ l ∈ (P.src i).labels r, r.w l := by
    rw [P.front]
    exact r.exactSize _ (P.src i).valid _
  constructor
  · simp_rw [he]
    rw [← Finset.sum_biUnion hd]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
      r.nonneg i)).trans ht
  let T (i : Fin a.m) := ((P.src i).labels r).filter fun l => m+1 ≤ r.gen l
  have hT : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin a.m))) T := by
    intro i hi j hj hij
    exact (hd hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  calc
    _ ≤ ∑ i, ∑ l ∈ T i, r.w l := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hz : (a.f i).extra = 0
      · rw [hz]
        exact Finset.sum_nonneg fun _ _ => r.nonneg _
      refine ((sizes _).2.2.1.trans_eq (he i)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => r.nonneg l))
      intro l hl
      obtain ⟨hb',hd',hp⟩ := r.mem_occ.mp hl
      have hy := (r.aligned _ (P.src i).valid (P.src i).j l hb' hd' hp).1
      have h₃ := (sizes (a.f i)).2.2.2.2.2 hz
      rw [P.front] at h₃
      exact Finset.mem_filter.mpr ⟨hl,r.cutoff _ (hy.trans h₃)⟩
    _ ≤ _ := by
      rw [← Finset.sum_biUnion hT]
      refine le_trans ?_ (ha (m+1))
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => r.nonneg l)
      intro l hl
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

theorem channel (r : Run G ι γ 1 δ C S K m) (i : Fin a.m) (d : Fin 4)
    {z : ℝ} (h : z ≠ 0 → family (a.f i) = d ∧ z ≤ size (a.f i)) :
    z ≤ ∑ l ∈ ((P.src i).labels r).filter (fun l => r.tr.order.family l = d), r.w l := by
  rw [P.front] at h
  refine (r.active (P.src i).valid (P.src i).j d h).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => r.nonneg l))
  intro l hl
  obtain ⟨hp,hb,hd,hf⟩ := (Finset.mem_filter.mp hl).2
  exact Finset.mem_filter.mpr ⟨r.mem_occ.mpr ⟨hb,hd,hp⟩,hf⟩

def tagged (hg : 1 < γ) (hb : 0 < b) (hf : r.Fast b)
    (hD : WaveConstant γ D K) (h : r.Initial D A V M)
    (hl : a.p 0 = (0,0,entropy γ (reference γ))) (hr : a.p a.m = a.p 0)
    (hu : SliceEq 1 (Trains.slopeTrace γ b u) (slabProfile γ a 6)) :
    Trains.Tagged γ b V S M δ r.aux K (reference γ) u a G r.tr.order r.w := by
  have hw (i : Fin a.m) : (a.f i).OnRow γ δ S K (a.p i.val) (a.p (i.val+1)) (a.s i) := by
    rw [P.front,P.left,P.right,P.speed]
    exact r.accuracy _ (P.src i).valid _
  obtain ⟨hm,he⟩ := P.mass hg hb hf
  refine ⟨P.ordered,hu,?_,hr,hw,?_,?_,he,fun i => (P.src i).labels r,P.once hg hb hf,
    fun i => P.channel r i 0 (fun hz => (sizes _).2.2.2.1 (abs_ne_zero.mp hz)),
    fun i => P.channel r i 2 (fun hz => (sizes _).2.2.2.2.1 (abs_ne_zero.mp hz)),
    fun i => P.channel r i 3 (fun hz => ⟨(sizes _).2.2.2.2.2 hz,(sizes _).2.2.1⟩),?_⟩
  · rw [slabState,hl]
    exact train_zero hg
  · exact (Finset.sum_le_sum (fun i _ => (sizes _).2.1)).trans (hm.trans h.1)
  · have h₁ := hD.1
    exact row_small hD hw hl ((mul_le_mul_of_nonneg_left hm (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right r.coeff) r.total_nonneg).trans h.2.2))
  · intro i l hli
    obtain ⟨h₁,h₂,h₃⟩ := r.mem_occ.mp hli
    refine ⟨_,(P.src i).valid,_,Ico_subset_Icc_self (P.src i).time,h₁,h₂,?_,?_⟩
    · rw [(P.src i).onGraph]
      exact (wall_bounds hg hb _).1
    · exact ((P.src i).pos hli).trans (P.pos i).symm
end Part


/-! Construction of the section. The cursor is the number of fronts at
the left of the cut, including those meeting the cut exactly at a face. -/

private theorem wall_test (hg : 1 < γ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    wall γ b x ≤ wall γ b y ↔ y ≤ x := by
  have hχ := chi_pos hg b
  unfold wall
  rw [add_le_add_iff_left,div_le_div_iff_of_pos_right hχ,sub_le_sub_iff_left,
    show clip x = x by simp [clip, min_eq_left hx.2.le, max_eq_right hx.1.le]]
  exact ⟨fun h => (min_le_iff.mp ((le_max_right _ _).trans h)).resolve_right hx.2.not_ge,
    fun h => max_le hx.1.le ((min_le_left _ _).trans h)⟩

private theorem wall_face (hg : 1 < γ) (b : ℝ) {t : ℝ}
    (hl : 6 < t) (hu : t ≤ 6+1/chi γ b) (y : ℝ) :
    t ≤ wall γ b y ↔ y ≤ 1-(t-6)*chi γ b := by
  have hχ := chi_pos hg b
  have ha := (le_div_iff₀ hχ).mp (show t-6 ≤ 1/chi γ b by linarith)
  have hb := mul_pos (sub_pos.mpr hl) hχ
  have hy : t ≤ wall γ b y ↔ clip y ≤ 1-(t-6)*chi γ b := by
    unfold wall
    rw [← sub_le_iff_le_add',le_div_iff₀ hχ]
    constructor <;> intro h <;> linarith
  rw [hy,clip,max_le_iff,min_le_iff]
  constructor
  · intro h
    exact h.2.resolve_right (by linarith)
  · exact fun h => ⟨by linarith,Or.inl h⟩

def rank (a : SlabData) (t x : ℝ) :=
  (Finset.univ.filter (fun i => slabPos a t i ≤ x)).card

def cursor (a : SlabData) (γ b t : ℝ) :=
  (Finset.univ.filter (fun i => t ≤ wall γ b (slabPos a t i))).card

theorem cursor_le (a : SlabData) (γ b t : ℝ) : cursor a γ b t ≤ a.m :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

theorem cursor_start (a : SlabData) (hg : 1 < γ) (hb : 0 < b)
    {t : ℝ} (ht : t ≤ 6) : cursor a γ b t = a.m := by
  unfold cursor
  rw [Finset.filter_true_of_mem (fun i _ => ht.trans (wall_bounds hg hb _).1)]
  simp

theorem cursor_stop (a : SlabData) (hg : 1 < γ) {b t : ℝ} (ht : 6+1/chi γ b < t) :
    cursor a γ b t = 0 := by
  have h (i : Fin a.m) : ¬ t ≤ wall γ b (slabPos a t i) := by
    have ha := div_le_div_of_nonneg_right (sub_le_self (1:ℝ)
      (show 0 ≤ clip (slabPos a t i) from le_max_left _ _)) (chi_pos hg b).le
    unfold wall
    linarith
  simp [cursor,h]

private theorem face_state (hg : 1 < γ) (hb : 0 < b) {k : ℕ} (hk : k < G.N)
    (r : Run G ι γ 1 δ C S K m) :
    (G.b k).p (cursor (G.b k) γ b (G.t (k+1))) =
    (G.b (k+1)).p (cursor (G.b (k+1)) γ b (G.t (k+1))) := by
  rcases le_or_gt (G.t (k+1)) 6 with ht|ht
  · rw [cursor_start _ hg hb ht,cursor_start _ hg hb ht,(r.tails k hk.le).2,
      (r.tails (k+1) hk).2,(r.tails k hk.le).1,(r.tails (k+1) hk).1]
  rcases le_or_gt (G.t (k+1)) (6+1/chi γ b) with hu|hu
  · have he := congrFun (r.matchRow k hk) (1-(G.t (k+1)-6)*chi γ b)
    let y := 1-(G.t (k+1)-6)*chi γ b
    have hn (a : SlabData) : cursor a γ b (G.t (k+1)) = rank a (G.t (k+1)) y := by
      simp only [cursor,rank,y,wall_face hg b ht hu]
    rw [hn,hn]
    have inj (p q : ℝ × ℝ × ℝ) (he : rowGas γ p = rowGas γ q) : p = q := by
      unfold rowGas at he
      obtain ⟨hq,hv⟩ := (contact_iff hg _ _ _ _ _ _).mp (congrArg (flux γ) he)
      have hs := congrArg (entropy γ) he
      rw [gasState_entropy hg,gasState_entropy hg] at hs
      exact Prod.ext hq (Prod.ext hv hs)
    exact inj _ _ he
  rw [cursor_stop _ hg hu,cursor_stop _ hg hu,(r.tails k hk.le).1,(r.tails (k+1) hk).1]

theorem Fast.slab (h : r.Fast b) (hg : 1 < γ) (hb : 0 < b) {k : ℕ}
    (hk : k ≤ G.N) (j : Fin (G.b k).m) :
    StrictMono (fun t => t-wall γ b (slabPos (G.b k) t j)) := by
  intro s t ht
  have hy : (t-s)*(-chi γ b+b/8) ≤ slabPos (G.b k) t j - slabPos (G.b k) s j := by
    unfold slabPos
    linarith only [mul_le_mul_of_nonneg_left (h k hk j) (sub_nonneg.mpr ht.le)]
  have hs := (mul_pos (by positivity) (sub_pos.mpr ht)).trans_le (progress hg hb ht.le hy)
  exact sub_pos.mp (pos_of_mul_pos_right hs (chi_pos hg _).le)

private theorem rank_test {t x : ℝ} (h : Monotone (slabPos a t)) (i : Fin a.m) :
    i.val < rank a t x ↔ slabPos a t i ≤ x :=
  Fin.lt_card_filter_univ_iff_apply_of_imp (fun j => slabPos a t j ≤ x)
    (fun _ _ he hy => (h he).trans hy)

private theorem cursor_test (hg : 1 < γ) {t : ℝ} (h : Monotone (slabPos a t))
    (i : Fin a.m) :
    i.val < cursor a γ b t ↔ t ≤ wall γ b (slabPos a t i) :=
  Fin.lt_card_filter_univ_iff_apply_of_imp (fun j => t ≤ wall γ b (slabPos a t j))
    (fun _ _ he hy => hy.trans (wall_anti hg b (h he)))

theorem cut (r : Run G ι γ 1 δ C S K m) (hg : 1 < γ)
    {k n : ℕ} (hk : k ≤ G.N)
    (hl : cursor (G.b k) γ b (G.t (k+1)) ≤ n) (hu : n < cursor (G.b k) γ b (G.t k)) :
    ∃ z : Origin G γ b, z.k = k ∧ z.j.val = n := by
  let j : Fin (G.b k).m := ⟨n,hu.trans_le (cursor_le _ _ _ _)⟩
  have h₁ := (cursor_test (b := b) hg (r.faces k hk).1 j).mp hu
  have h₂ := lt_of_not_ge (mt (cursor_test (b := b) hg (r.faces k hk).2 j).mpr (not_lt.mpr hl))
  let f := fun t => t-wall γ b (slabPos (G.b k) t j)
  have hc : Continuous f := by unfold f wall clip slabPos; fun_prop
  have ht : G.t k ≤ G.t (k+1) := r.time (mem_Iic.mpr (by omega))
    (mem_Iic.mpr (by omega)) (by omega)
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc ht hc.continuousOn
    (show (0:ℝ) ∈ Icc (f (G.t k)) (f (G.t (k+1))) from
      ⟨sub_nonpos.mpr h₁,(sub_pos.mpr h₂).le⟩)
  have he' : t < G.t (k+1) := lt_of_le_of_ne ht'.2 (by
    intro hh
    rw [hh] at he
    exact (sub_pos.mpr h₂).ne' he)
  exact ⟨⟨k,j,hk,t,⟨ht'.1,he'⟩,sub_eq_zero.mp he⟩,rfl,rfl⟩


theorem Origin.before (z y : Origin G γ b) (h : r.Fast b) (hg : 1 < γ) (hb : 0 < b)
    (hs : y.k < z.k ∨ y.k = z.k ∧ z.j.val < y.j.val) : z.x ≤ y.x := by
  have ha (ht : y.t < z.t) : z.x ≤ y.x := by
    by_contra! hh
    exact ht.not_ge (z.onGraph.trans_le
      ((wall_anti hg b hh.le).trans_eq y.onGraph.symm))
  rcases hs with hs|⟨hs,hi⟩
  · apply ha
    exact y.time.2.trans_le ((r.time (mem_Iic.mpr (by have := y.valid; omega))
      (mem_Iic.mpr (by have := z.valid; omega)) hs).trans z.time.1)
  rcases z with ⟨k,j,hk,t,ht,he⟩
  rcases y with ⟨l,i,hl,s,hs',he'⟩
  dsimp only at hs hi ha
  subst l
  have hm := between_faces (r.faces k hk).1 (r.faces k hk).2 s (Ico_subset_Icc_self hs')
  have h₀ : slabPos (G.b k) s j ≤ slabPos (G.b k) s i := hm (Fin.le_def.mpr hi.le)
  rcases lt_trichotomy s t with hst|hst|hst
  · exact ha hst
  · subst t
    exact h₀
  · have hh : t-wall γ b (slabPos (G.b k) t j) < s-wall γ b (slabPos (G.b k) s j) :=
      h.slab hg hb hk j hst
    linarith only [hh,he,he',wall_anti hg b h₀]

abbrev prepend (z : Origin G γ b) (a : SlabData) : SlabData where
  m := a.m+1
  p := fun n => Nat.casesOn n z.left a.p
  f := Fin.cases z.front a.f
  s := Fin.cases z.speed a.s
  a := Fin.cases (z.x-z.speed*6) a.a

@[simp] theorem prepend_zero (z : Origin G γ b) (a : SlabData) :
    slabPos (prepend z a) 6 0 = z.x := by
  change z.x-z.speed*6+z.speed*6 = _
  ring

@[simp] theorem prepend_succ (z : Origin G γ b) (a : SlabData) (j : Fin a.m) :
    slabPos (prepend z a) 6 j.succ = slabPos a 6 j := by
  simp [slabPos]

theorem prepend_right (z : Origin G γ b) (a : SlabData) {x : ℝ} (hx : z.x ≤ x) :
    slabProfile γ (prepend z a) 6 x = slabProfile γ a 6 x := by
  have he : rank (prepend z a) 6 x = rank a 6 x + 1 := by
    unfold rank
    simp only [Finset.card_filter]
    change (∑ i : Fin (a.m+1), if slabPos (prepend z a) 6 i ≤ x then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [prepend_zero,prepend_succ,ite_eq_left hx,add_comm]
  change rowGas γ ((prepend z a).p (rank (prepend z a) 6 x)) = _
  rw [he]
  rfl

theorem prepend_left (z : Origin G γ b) (a : SlabData) {x : ℝ} (hx : x < z.x)
    (hm : Monotone (slabPos (prepend z a) 6)) :
    slabProfile γ (prepend z a) 6 x = rowGas γ z.left := by
  have he : rank (prepend z a) 6 x = 0 := by
    have ht : x < slabPos (prepend z a) 6 0 := by rwa [prepend_zero]
    exact Nat.eq_zero_of_not_pos fun hh => ht.not_ge ((rank_test hm 0).mp hh)
  change rowGas γ ((prepend z a).p (rank (prepend z a) 6 x)) = _
  rw [he]
  rfl

def Part.push (P : Part G γ b a) (z : Origin G γ b) (h : r.Fast b) (hg : 1 < γ) (hb : 0 < b)
    (he : z.right = a.p 0) (hz : ∀ i, (P.src i).k < z.k ∨
      (P.src i).k = z.k ∧ z.j.val < (P.src i).j.val) :
    Part G γ b (prepend z a) where
  src := Fin.cases z P.src
  ordered := by
    change Monotone (fun i : Fin (a.m+1) => slabPos (prepend z a) 6 i)
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact le_rfl
    · rename_i j
      simp only [prepend_zero,prepend_succ,P.pos]
      exact z.before _ h hg hb (hz j)
    · simp at hij
    · simp only [prepend_succ]
      exact P.ordered (Fin.succ_le_succ_iff.mp hij)
  sort := by
    intro i j hij
    change Fin (a.m+1) at i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim ((lt_irrefl _) hij)
    · rename_i j
      simpa using hz j
    · exact False.elim ((not_lt_of_ge (Fin.zero_le _)) hij)
    · simpa using P.sort _ _ (Fin.succ_lt_succ_iff.mp hij)
  pos := by
    intro i
    change Fin (a.m+1) at i
    cases i using Fin.cases
    · exact prepend_zero z a
    · rename_i i
      simpa using P.pos i
  front := by
    intro i
    change Fin (a.m+1) at i
    cases i using Fin.cases
    · rfl
    · rename_i i
      simpa [prepend] using P.front i
  speed := by
    intro i
    change Fin (a.m+1) at i
    cases i using Fin.cases
    · rfl
    · rename_i i
      simpa [prepend] using P.speed i
  left := by
    intro i
    change Fin (a.m+1) at i
    cases i using Fin.cases
    · rfl
    · rename_i i
      simpa [prepend] using P.left i
  right := by
    intro i
    change Fin (a.m+1) at i
    cases i using Fin.cases
    · exact he.symm
    · rename_i i
      simpa [prepend] using P.right i


theorem Fast.retreat (h : r.Fast b) (hg : 1 < γ) (hb : 0 < b)
    {k : ℕ} (hk : k ≤ G.N) :
    Antitone (cursor (G.b k) γ b) := by
  intro s t hst
  refine Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  exact sub_nonpos.mp (((h.slab hg hb hk j).monotone hst).trans
    (sub_nonpos.mpr (Finset.mem_filter.mp hj).2))

private theorem cursor_rank (hg : 1 < γ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    cursor a γ b (wall γ b x) = rank a (wall γ b x) x := by
  simp only [cursor,rank,wall_test hg hx]

def expected (G : FrontHistory) (u : Path) (γ b : ℝ) (k n : ℕ) (x : ℝ) :=
  let t := wall γ b x
  if t < G.t k then Trains.slopeTrace γ b u x
  else if t < G.t (k+1) then rowGas γ ((G.b k).p (max n (rank (G.b k) t x)))
  else rowGas γ ((G.b k).p n)

def Built (G : FrontHistory) (u : Path) (γ b : ℝ) (k n : ℕ) :=
  ∃ (a : SlabData) (P : Part G γ b a),
    a.p 0 = (G.b k).p n ∧ a.p a.m = (0,0,entropy γ (reference γ)) ∧
    (∀ i, (P.src i).k < k ∨ (P.src i).k = k ∧ n ≤ (P.src i).j.val) ∧
    ∀ x ∈ Ioo (0:ℝ) 1, slabProfile γ a 6 x = expected G u γ b k n x

def Complete (G : FrontHistory) (u : Path) (γ b : ℝ) (k : ℕ) (p : ℝ × ℝ × ℝ) :=
  ∃ (a : SlabData) (P : Part G γ b a),
    a.p 0 = p ∧ a.p a.m = (0,0,entropy γ (reference γ)) ∧
    (∀ i, (P.src i).k < k) ∧
    ∀ x ∈ Ioo (0:ℝ) 1, slabProfile γ a 6 x =
      if wall γ b x < G.t k then Trains.slopeTrace γ b u x else rowGas γ p


private theorem insert (hg : 1 < γ) (hb : 0 < b) (h : r.Fast b)
    {k n : ℕ} (hk : k ≤ G.N)
    (hl : cursor (G.b k) γ b (G.t (k+1)) ≤ n) (hu : n < cursor (G.b k) γ b (G.t k))
    (H : Built G u γ b k (n+1)) : Built G u γ b k n := by
  obtain ⟨a,P,ha,ht,hs,he⟩ := H
  obtain ⟨⟨l,j,hj,t,ht',hgraph⟩,h₁,h₂⟩ := r.cut hg hk hl hu
  dsimp only at h₁ h₂
  subst l n
  let z : Origin G γ b := ⟨k,j,hj,t,ht',hgraph⟩
  let Y := P.push z h hg hb ha.symm (fun i => hs i)
  refine ⟨prepend z a,Y,rfl,ht,?_,?_⟩
  · intro i
    change Fin (a.m+1) at i
    cases i using Fin.cases
    · exact Or.inr ⟨rfl,le_rfl⟩
    · rename_i i
      change (Fin.cases (motive := fun _ => Origin G γ b) z P.src i.succ).k < k ∨ (Fin.cases (motive := fun _ => Origin G γ b) z P.src i.succ).k = k ∧
        j.val ≤ (Fin.cases (motive := fun _ => Origin G γ b) z P.src i.succ).j.val
      simp only [Fin.cases_succ]
      exact (hs i).imp_right (fun h' => ⟨h'.1,Nat.le_of_succ_le h'.2⟩)
  intro x hx
  have hzx : z.x ≤ x ↔ wall γ b x ≤ t := by rw [hgraph]; exact (wall_test hg hx _).symm
  by_cases hx₀ : wall γ b x < G.t k
  · rw [prepend_right z a (hzx.mpr (hx₀.le.trans ht'.1)),he x hx]
    simp [expected,hx₀]
  by_cases hx₁ : wall γ b x < G.t (k+1)
  · have hv : wall γ b x ∈ Icc (G.t k) (G.t (k+1)) := ⟨not_lt.mp hx₀,hx₁.le⟩
    have hm := between_faces (r.faces k hk).1 (r.faces k hk).2 _ hv
    have hc : j.val < rank (G.b k) (wall γ b x) x ↔ z.x ≤ x := by
      rw [rank_test hm,hzx,← wall_test hg hx]
      have hw := (h.slab hg hb hk j).le_iff_le (a := wall γ b x) (b := t)
      change wall γ b x - wall γ b (slabPos (G.b k) (wall γ b x) j) ≤
        t-wall γ b (slabPos (G.b k) t j) ↔ _ at hw
      rw [← hgraph,sub_self,sub_nonpos] at hw
      exact hw
    by_cases hzx' : z.x ≤ x
    · rw [prepend_right z a hzx',he x hx]
      simp only [expected,ite_eq_right hx₀,ite_eq_left hx₁,
        max_eq_right (hc.mpr hzx').le,max_eq_right (show j.val+1 ≤ _ from hc.mpr hzx')]
    · rw [prepend_left z a (lt_of_not_ge hzx') Y.ordered]
      simp only [expected,ite_eq_right hx₀,ite_eq_left hx₁,
        max_eq_left (le_of_not_gt (mt hc.mp hzx'))]
      rfl
  have hy := ht'.2.trans_le (le_of_not_gt hx₁)
  rw [prepend_left z a (lt_of_not_ge (mt hzx.mp hy.not_ge)) Y.ordered]
  simp only [expected,ite_eq_right hx₀,ite_eq_right hx₁]
  rfl


theorem Fast.advance (h : r.Fast b) (hg : 1 < γ) (hb : 0 < b)
    (he : G.Evolves γ δ M r.aux S K (reference γ) u) (k : ℕ) (hk : k ≤ G.N)
    (H : Complete G u γ b k ((G.b k).p (cursor (G.b k) γ b (G.t k)))) :
    Complete G u γ b (k+1) ((G.b k).p (cursor (G.b k) γ b (G.t (k+1)))) := by
  let hi := cursor (G.b k) γ b (G.t k)
  let lo := cursor (G.b k) γ b (G.t (k+1))
  have hm := h.retreat hg hb hk
  have htk : G.t k ≤ G.t (k+1) := r.time (mem_Iic.mpr (by omega))
    (mem_Iic.mpr (by omega)) (by omega)
  have hv : Built G u γ b k hi := by
    obtain ⟨a,P,h₀,h₁,h₂,h₃⟩ := H
    refine ⟨a,P,h₀,h₁,fun i => Or.inl (h₂ i),?_⟩
    intro x hx
    rw [h₃ x hx]
    by_cases ht : wall γ b x < G.t k
    · simp [expected,ht]
    have hq := hm (le_of_not_gt ht)
    rw [cursor_rank hg hx] at hq
    simp [expected,hi,ht,max_eq_left hq]
  have fold (n : ℕ) (hl : lo ≤ n) (hu : n ≤ hi) : Built G u γ b k n := by
    induction hu using Nat.decreasingInduction with
    | self => exact hv
    | of_succ n hn ih =>
      exact insert hg hb h hk hl hn (ih (Nat.le_succ_of_le hl))
  obtain ⟨a,P,h₀,h₁,h₂,h₃⟩ := fold lo le_rfl (hm htk)
  refine ⟨a,P,h₀,h₁,fun i => ?_,?_⟩
  · rcases h₂ i with hh|hh
    · exact Nat.lt_succ_of_lt hh
    · exact Nat.lt_succ_of_le hh.1.le
  intro x hx
  rw [h₃ x hx]
  by_cases ht : wall γ b x < G.t k
  · simp [expected,ht,ht.trans_le htk]
  by_cases ht' : wall γ b x < G.t (k+1)
  · have hq := hm ht'.le
    rw [cursor_rank hg hx] at hq
    simp only [expected,lo,ite_eq_right ht,ite_eq_left ht',max_eq_right hq]
    have ha := ((he.2.2.2.2 k hk).1 (wall γ b x) ⟨le_of_not_gt ht,ht'.le⟩).2
    have hw : wall γ b x = 6+(1-x)/chi γ b :=
      by simp [wall,clip,min_eq_left hx.2.le,max_eq_right hx.1.le]
    rw [Trains.slopeTrace,← hw,ha]
    rfl
  simp [expected,lo,ht,ht']

theorem Fast.section_exists (h : r.Fast b) (hg : 1 < γ) (hb : 0 < b)
    (he : G.Evolves γ δ M r.aux S K (reference γ) u) :
    ∃ (a : SlabData) (_ : Part G γ b a), a.p 0 = (0,0,entropy γ (reference γ)) ∧
      a.p a.m = a.p 0 ∧ SliceEq 1 (Trains.slopeTrace γ b u) (slabProfile γ a 6) := by
  have init : Complete G u γ b 0 ((G.b 0).p (cursor (G.b 0) γ b (G.t 0))) := by
    rw [cursor_start _ hg hb (by rw [r.start]; norm_num),(r.tails 0 (Nat.zero_le _)).2,
      (r.tails 0 (Nat.zero_le _)).1]
    let a : SlabData := ⟨0,fun _ => (0,0,entropy γ (reference γ)),Fin.elim0,Fin.elim0,Fin.elim0⟩
    let P : Part G γ b a := ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    refine ⟨a,P,rfl,rfl,fun i => Fin.elim0 i,fun x _ => ?_⟩
    rw [ite_eq_right (by linarith [r.start,(wall_bounds hg hb x).1] : ¬ wall γ b x < G.t 0)]
    rfl
  have run (k : ℕ) (hk : k ≤ G.N) :
      Complete G u γ b (k+1) ((G.b k).p (cursor (G.b k) γ b (G.t (k+1)))) := by
    induction k with
    | zero => exact h.advance hg hb he 0 hk init
    | succ k ih =>
      have h₀ := ih (by omega)
      rw [face_state hg hb hk r] at h₀
      exact h.advance hg hb he _ hk h₀
  obtain ⟨a,P,h₀,h₁,_,h₃⟩ := run G.N le_rfl
  have ht : G.t (G.N+1) = 8 := he.2.2.2.1
  have hh : 6+1/chi γ b < G.t (G.N+1) := by
    have hx := (wall_bounds hg hb 0).2
    norm_num [wall,clip] at hx
    rw [one_div]
    linarith
  rw [cursor_stop _ hg hh,(r.tails G.N le_rfl).1] at h₀
  refine ⟨a,P,h₀,h₁.trans h₀.symm,?_⟩
  unfold SliceEq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [h₃ x hx,ite_eq_left (by linarith [(wall_bounds hg hb x).2] : wall γ b x < G.t (G.N+1))]


theorem section_tagged (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1)
    (hδ : δ ≤ b/64) (hv : V ≤ b/64) (hD : WaveConstant γ D K) (h : r.Initial D A V M)
    (he : G.Evolves γ δ M r.aux S K (reference γ) u) :
    ∃ a, Nonempty (Trains.Tagged γ b V S M δ r.aux K (reference γ) u a G r.tr.order r.w) := by
  have hf := fast hg hb hb' hδ hv hD h
  obtain ⟨a,P,hl,hr,hu⟩ := hf.section_exists hg hb he
  exact ⟨a,⟨P.tagged hg hb hf hD h hl hr hu⟩⟩

theorem section_history (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1)
    (hδ : δ ≤ b/64) (hv : V ≤ b/64) (hD : WaveConstant γ D K) (h : r.Initial D A V M)
    (he : G.Evolves γ δ M r.aux S K (reference γ) u)
    (hgain : RecordedGain γ 1 A 8 S r.aux (u 0) (Trains.slopeTrace γ b u)) :
    Trains.History γ b A V S M δ r.aux K (reference γ) 4 u := by
  obtain ⟨a,⟨P⟩⟩ := section_tagged hg hb hb' hδ hv hD h he
  have hl := r.labels hD h
  exact ⟨⟨G,ι,inferInstance,inferInstance,r.tr.L,r.tr.R,r.tr.order,r.w,C,he,hl⟩,
    fun _ => ⟨a,P.toCrossing hl he hgain⟩⟩


end Glass.Evolution12.Run

#print axioms Glass.Evolution12.Run.speed_gap
#print axioms Glass.Evolution12.Run.Fast.once
#print axioms Glass.Evolution12.Run.Part.mass
#print axioms Glass.Evolution12.Run.Fast.section_exists
#print axioms Glass.Evolution12.Run.section_history

