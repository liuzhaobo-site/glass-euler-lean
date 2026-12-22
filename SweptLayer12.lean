import Green12
import Crossing12
import Next.SlabMass

/-! A direct trace estimate on actual runs. The clipped signed distance in
time is a monotone potential along each label between its birth and death.
Its increments are summed before passing to the compactness limit. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace Glass.Evolution12.Run.Swept
open Green12
variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ b δ C S D B M h : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
  {r : Run G ι γ 1 δ C S K m} {U : Path} {k : ℕ}

def wallTime (γ b : ℝ) := line 6 (1/chi γ b)
def cap (h u : ℝ) := max 0 (min u h)
def rate (γ b S : ℝ) := S / (b/8/chi γ b)
def height (γ b h : ℝ) (a : SlabData) (j : Fin a.m) (t : ℝ) :=
  cap h (t-wallTime γ b (slabPos a t j))

theorem cap_mem (hh : 0 ≤ h) (u : ℝ) : cap h u ∈ Icc 0 h :=
  ⟨le_max_left _ _,max_le hh (min_le_right _ _)⟩

theorem progress (hg : 1 < γ) (hf : Fast r b) (hk : k ≤ G.N)
    (j : Fin (G.b k).m) {s t : ℝ} (hst : s ≤ t) :
    b/8/chi γ b*(t-s) ≤
      (t-wallTime γ b (slabPos (G.b k) t j))-(s-wallTime γ b (slabPos (G.b k) s j)) := by
  have hc := chi_pos hg b
  rw [div_mul_eq_mul_div,div_le_iff₀ hc]
  unfold wallTime line slabPos
  have he := mul_le_mul_of_nonneg_right (hf k hk j) (sub_nonneg.mpr hst)
  field_simp
  linarith only [he]

theorem increasing (hg : 1 < γ) (hb : 0 < b) (hf : Fast r b) (hk : k ≤ G.N)
    (j : Fin (G.b k).m) :
    Monotone (height γ b h (G.b k) j) := by
  intro s t hst
  have hc := chi_pos hg b
  exact max_le_max le_rfl (min_le_min (sub_nonneg.mp
    ((mul_nonneg (by positivity) (sub_nonneg.mpr hst)).trans (progress hg hf hk j hst))) le_rfl)

theorem row_time (r : Run G ι γ 1 δ C S K m) (hk : k ≤ G.N) : G.t k ≤ G.t (k+1) :=
  r.time (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)

def rise (γ b h : ℝ) (G : FrontHistory) (k : ℕ) (j : Fin (G.b k).m) :=
  height γ b h (G.b k) j (G.t (k+1)) - height γ b h (G.b k) j (G.t k)

theorem sweep (hg : 1 < γ) (hb : 0 < b) (hS : 0 ≤ S)
    (hf : Fast r b) (hk : k ≤ G.N) (j : Fin (G.b k).m) :
    ∃ a : ℝ, ∀ t ∈ Icc (G.t k) (G.t (k+1)),
      t-wallTime γ b (slabPos (G.b k) t j) ∈ Icc 0 h →
      slabPos (G.b k) t j ∈ Icc a (a + rate γ b S * rise γ b h G k j) := by
  let X := fun t => slabPos (G.b k) t j
  let A := {x | ∃ t ∈ Icc (G.t k) (G.t (k+1)), t-wallTime γ b (X t) ∈ Icc 0 h ∧ X t = x}
  let L := rate γ b S * rise γ b h G k j
  have hc := chi_pos hg b
  have hi := increasing (h := h) hg hb hf hk j
  have he (t : ℝ) (ht : t-wallTime γ b (X t) ∈ Icc 0 h) :
      height γ b h (G.b k) j t = t-wallTime γ b (X t) :=
    (congrArg (max (0:ℝ)) (min_eq_left ht.2)).trans (max_eq_right ht.1)
  have hd {s t : ℝ} (hs : s ∈ Icc (G.t k) (G.t (k+1))) (ht : t ∈ Icc (G.t k) (G.t (k+1)))
      (hs' : s-wallTime γ b (X s) ∈ Icc 0 h) (ht' : t-wallTime γ b (X t) ∈ Icc 0 h)
      (hst : s ≤ t) : |X t - X s| ≤ L := by
    have hp := progress hg hf hk j hst
    have hd : b/8/chi γ b*(t-s) ≤ rise γ b h G k j := by
      refine hp.trans ?_
      change (t-wallTime γ b (X t))-(s-wallTime γ b (X s)) ≤ _
      rw [← he t ht',← he s hs']
      exact sub_le_sub (hi ht.2) (hi hs.1)
    have hx : |X t-X s| ≤ S*(t-s) := by
      unfold X slabPos
      rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hst)]
      exact mul_le_mul_of_nonneg_right (r.speed k hk j).1 (sub_nonneg.mpr hst)
    unfold L rate
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).mpr hd) hS)
  have dist (x y : ℝ) (hx : x ∈ A) (hy : y ∈ A) : x ≤ y+L := by
    obtain ⟨s,hs,hs',rfl⟩ := hx
    obtain ⟨t,ht,ht',rfl⟩ := hy
    rcases le_total s t with hst|hts
    · linarith only [(abs_le.mp (hd hs ht hs' ht' hst)).1]
    · linarith only [(abs_le.mp (hd ht hs ht' hs' hts)).2]
  refine ⟨sSup A - L,fun t ht ht' => ?_⟩
  have hm : X t ∈ A := ⟨t,ht,ht',rfl⟩
  have hu : X t+L ∈ upperBounds A := fun y hy => dist _ _ hy hm
  change X t ∈ Icc _ (_+L)
  rw [sub_add_cancel]
  exact ⟨sub_le_iff_le_add.mpr (csSup_le ⟨_,hm⟩ hu),le_csSup ⟨_,hu⟩ hm⟩


def potential (r : Run G ι γ 1 δ C S K m) (b h : ℝ) (k : ℕ) (i : ι) : ℝ :=
  if k < r.tr.birth i then 0 else if k < r.tr.death i ∧ k ≤ G.N then
    cap h (G.t k - wallTime γ b (G.position k (G.t k) (r.tr.order.pos k i))) else h

def totalHeight (r : Run G ι γ 1 δ C S K m) (b h : ℝ) (k : ℕ) : ℝ :=
  ∑ i, potential r b h k i * r.w i

theorem potential_mem (r : Run G ι γ 1 δ C S K m) (hh : 0 ≤ h) (b : ℝ) (k : ℕ) (i : ι) :
    potential r b h k i ∈ Icc 0 h := by
  unfold potential
  split_ifs
  · exact left_mem_Icc.mpr hh
  · exact cap_mem hh _
  · exact right_mem_Icc.mpr hh

theorem rise_le (hh : 0 ≤ h) (hk : k ≤ G.N) (j : Fin (G.b k).m)
    (i : ι) (hi : i ∈ r.occ k j.val) :
    rise γ b h G k j ≤ potential r b h (k+1) i - potential r b h k i := by
  obtain ⟨hb,hd,he⟩ := r.mem_occ.mp hi
  have hp : potential r b h k i = height γ b h (G.b k) j (G.t k) := by
    simp [potential,not_lt.mpr hb,hd,hk,he,height,FrontHistory.position,j.isLt]
  unfold rise
  rw [hp]
  refine sub_le_sub ?_ le_rfl
  unfold potential
  rw [ite_eq_right (show ¬ k+1 < r.tr.birth i by omega)]
  split
  · next hy =>
    rw [r.follow (k := k) (by omega) i hb hy.1,he]
    simp [height,FrontHistory.position,j.isLt]
  exact (cap_mem hh _).2

theorem gain_nonneg (hg : 1 < γ) (hb : 0 < b) (hh : 0 ≤ h) (hf : Fast r b)
    (hk : k ≤ G.N) (i : ι) : 0 ≤ potential r b h (k+1) i - potential r b h k i := by
  by_cases hi : k < r.tr.birth i
  · rw [show potential r b h k i = 0 by simp [potential,hi],sub_zero]
    exact (potential_mem r hh b _ i).1
  by_cases hd : k < r.tr.death i
  · have hv := r.valid k hk i (not_lt.mp hi) hd
    let j := (⟨_,hv⟩ : Fin (G.b k).m)
    have hm : i ∈ r.occ k j.val := r.mem_occ.mpr ⟨not_lt.mp hi,hd,rfl⟩
    exact (sub_nonneg.mpr (increasing hg hb hf hk j (row_time r hk))).trans (rise_le hh hk j i hm)
  have he : potential r b h (k+1) i = h := by
    simp [potential,show ¬ k+1 < r.tr.birth i by omega,show ¬ k+1 < r.tr.death i by omega]
  rw [he]
  exact sub_nonneg.mpr (potential_mem r hh b k i).2

theorem row_growth (hg : 1 < γ) (hb : 0 < b) (hh : 0 ≤ h) (hf : Fast r b) (hk : k ≤ G.N) :
    (∑ j, rise γ b h G k j * size ((G.b k).f j)) ≤
      totalHeight r b h (k+1) - totalHeight r b h k := by
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (G.b k).m)))
      (fun j : Fin (G.b k).m => r.occ k j.val) := by
    intro j _ l _ hne
    exact Finset.disjoint_left.mpr fun _ hj hl =>
      hne (Fin.ext ((r.mem_occ.mp hj).2.2.symm.trans (r.mem_occ.mp hl).2.2))
  let w (i : ι) := (potential r b h (k+1) i - potential r b h k i) * r.w i
  calc
    _ ≤ ∑ j : Fin (G.b k).m, ∑ i ∈ r.occ k j.val, w i := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [r.exactSize k hk,Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (rise_le hh hk j i hi) (r.nonneg i)
    _ ≤ ∑ i, w i := by
      rw [← Finset.sum_biUnion hd]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (gain_nonneg hg hb hh hf hk i) (r.nonneg i)
    _ = _ := by simp only [w,totalHeight,sub_mul,Finset.sum_sub_distrib]


theorem jump_bound (hg : 1 < γ) (hk : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ S : ℝ} {a : SlabData} (j : Fin a.m),
      (a.f j).OnRow γ δ S K (a.p j.val) (a.p (j.val+1)) (a.s j) →
      ‖slabState γ a (j.val+1)-slabState γ a j.val‖ ≤ D * size (a.f j) := by
  have hu : ContDiff ℝ 1 (rowGas γ) := (rowGas_smooth γ).of_le (by decide)
  obtain ⟨L,hL⟩ := hu.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨W,hW,hw⟩ := wave_magnitude hg hk
  let D := (L:ℝ)*(W+1)+1
  have hD : 0 < D := by unfold D; positivity
  have h₁ : (L:ℝ)*W ≤ D := by unfold D; linarith only [L.coe_nonneg]
  have h₂ : (L:ℝ) ≤ D := by unfold D; linarith only [mul_nonneg L.coe_nonneg hW.le]
  refine ⟨D,hD,?_⟩
  intro δ S a j hi
  unfold slabState size
  cases he : a.f j with
  | wave p i σ =>
    rw [he] at hi
    obtain ⟨_,hq,hp,hr,hσ,_⟩ := hi
    rw [hq,SliceFront.physicalMass,SliceFront.extra,add_zero]
    refine (hL.norm_sub_le hr hp).trans ?_
    refine (mul_le_mul_of_nonneg_left (hw i _ hp σ hσ) L.coe_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  | auxiliary e =>
    rw [he] at hi
    obtain ⟨hp,hq,hjump,_⟩ := hi
    rw [SliceFront.physicalMass,SliceFront.extra,zero_add,← hjump]
    exact (hL.norm_sub_le hq hp).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

theorem front_diff {a s l t x : ℝ} (hlt : l ≤ t)
    (h : front s a l x ≠ front s a t x) :
    |front s a l x - front s a t x| = 1 ∧ ∃ u ∈ Icc l t, x = a+s*u := by
  have hc : ContinuousOn (fun u => a+s*u) (Icc l t) := by fun_prop
  unfold front at *
  split_ifs at h ⊢ <;> try contradiction
  · next h₁ h₂ =>
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hlt hc
      (show x ∈ Icc (a+s*t) (a+s*l) from ⟨not_lt.mp h₂,h₁.le⟩)
    exact ⟨by norm_num,u,hu,he.symm⟩
  · next h₁ h₂ =>
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hlt hc
      (show x ∈ Icc (a+s*l) (a+s*t) from ⟨not_lt.mp h₁,h₂.le⟩)
    exact ⟨by norm_num,u,hu,he.symm⟩


theorem row_envelope (hg : 1 < γ) (hb : 0 < b) (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hf : Fast r b) (hk : k ≤ G.N) (hD : 0 ≤ D)
    (hd : ∀ j : Fin (G.b k).m,
      ‖slabState γ (G.b k) (j.val+1)-slabState γ (G.b k) j.val‖ ≤ D * size ((G.b k).f j))
    (he : G.Evolves γ δ M B S K (reference γ) U) :
    ∃ A : ℝ → ℝ, Integrable A (dx 1) ∧ (∀ x, 0 ≤ A x) ∧
      (∫ x, A x ∂dx 1) ≤ D * rate γ b S * (totalHeight r b h (k+1) - totalHeight r b h k) ∧
      ∀ x s t : ℝ, G.t k ≤ s → s ≤ t → t ≤ G.t (k+1) →
        wallTime γ b x ≤ s → t ≤ wallTime γ b x+h → ‖U s x-U t x‖ ≤ A x := by
  have hc := chi_pos hg b
  have hr : 0 ≤ rate γ b S := by unfold rate; positivity
  choose a ha using fun j => sweep (h := h) hg hb hS hf hk j
  let I (j : Fin (G.b k).m) := Icc (a j) (a j + rate γ b S * rise γ b h G k j)
  let F (j : Fin (G.b k).m) := (I j).indicator (fun _ => D * size ((G.b k).f j))
  have hi (j) (_ : j ∈ Finset.univ) : Integrable (F j) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hn (j x) : 0 ≤ F j x :=
    indicator_nonneg (fun _ _ => mul_nonneg hD (sizes _).1) x
  have ht := integrable_finsetSum _ hi
  have hnn (x : ℝ) : 0 ≤ ∑ j, F j x := Finset.sum_nonneg fun j _ => hn j x
  refine ⟨fun x => ∑ j, F j x,ht.integrableOn,hnn,?_,?_⟩
  · refine (setIntegral_le_integral ht (ae_of_all _ hnn)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (row_growth hg hb hh hf hk) (mul_nonneg hD hr)))
    rw [integral_finsetSum _ hi,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => le_of_eq ?_
    have hp : 0 ≤ rise γ b h G k j :=
      sub_nonneg.mpr (increasing hg hb hf hk j (row_time r hk))
    unfold F I
    rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le
      (le_add_of_nonneg_right (mul_nonneg hr hp)),smul_eq_mul,add_sub_cancel_left]
    ring
  intro x s t hs hst ht' hx hx'
  obtain ⟨hms,hs'⟩ := (he.2.2.2.2 k hk).1 s ⟨hs,hst.trans ht'⟩
  obtain ⟨hmt,ht''⟩ := (he.2.2.2.2 k hk).1 t ⟨hs.trans hst,ht'⟩
  let P := fun w : State => ‖w-U t x‖
  have he' : ‖U s x-U t x‖ = |P (U s x)-P (U t x)| := by simp [P]
  rw [he',hs',ht'',slab_reconstruction γ _ P _ hms,slab_reconstruction γ _ P _ hmt,
    slabSum,slabSum,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul]
  by_cases hc' : front ((G.b k).s j) ((G.b k).a j) s x =
      front ((G.b k).s j) ((G.b k).a j) t x
  · rw [hc',sub_self,abs_zero,mul_zero]
    exact hn j x
  obtain ⟨h₁,w,hw,hw'⟩ := front_diff hst hc'
  have hw'' : slabPos (G.b k) w j = x := hw'.symm
  have hm : x ∈ I j := by
    rw [← hw'']
    apply ha j w ⟨hs.trans hw.1,hw.2.trans ht'⟩
    rw [hw'']
    exact ⟨sub_nonneg.mpr (hx.trans hw.1),by linarith [hw.2]⟩
  unfold F
  rw [h₁,mul_one,indicator_of_mem hm,slabJump]
  have he'' := abs_norm_sub_norm_le (slabState γ (G.b k) j.val - U t x)
    (slabState γ (G.b k) (j.val+1) - U t x)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (slabState γ (G.b k) j.val) (slabState γ (G.b k) (j.val+1))] at he''
  exact he''.trans (hd j)


theorem cumulative (hg : 1 < γ) (hb : 0 < b) (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hf : Fast r b) (hD : 0 ≤ D)
    (hd : ∀ k ≤ G.N, ∀ j : Fin (G.b k).m,
      ‖slabState γ (G.b k) (j.val+1)-slabState γ (G.b k) j.val‖ ≤ D * size ((G.b k).f j))
    (he : G.Evolves γ δ M B S K (reference γ) U) (n : ℕ) (hn : n ≤ G.N+1) :
    ∃ A : ℝ → ℝ, Integrable A (dx 1) ∧ (∀ x, 0 ≤ A x) ∧
      (∫ x, A x ∂dx 1) ≤ D * rate γ b S * totalHeight r b h n ∧
      ∀ x s t : ℝ, 0 ≤ s → s ≤ t → t ≤ G.t n →
        wallTime γ b x ≤ s → t ≤ wallTime γ b x+h → ‖U s x-U t x‖ ≤ A x := by
  induction n with
  | zero =>
    have hc := chi_pos hg b
    have hr : 0 ≤ rate γ b S := by unfold rate; positivity
    refine ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,?_,?_⟩
    · rw [integral_zero]
      exact mul_nonneg (mul_nonneg hD hr) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (potential_mem r hh b 0 i).1 (r.nonneg i))
    intro x s t hs hst ht _ _
    rw [r.start] at ht
    simp [le_antisymm hst (ht.trans hs)]
  | succ n ih =>
    have hk : n ≤ G.N := by omega
    obtain ⟨A,hA,hA₀,hA',ha⟩ := ih (by omega)
    obtain ⟨E,hE,hE₀,hE',he'⟩ := row_envelope hg hb hS hh hf hk hD (hd n hk) he
    refine ⟨fun x => A x + E x,hA.add hE,fun x => add_nonneg (hA₀ x) (hE₀ x),?_,?_⟩
    · rw [integral_add hA hE]
      exact (add_le_add hA' hE').trans_eq (by ring)
    intro x s t hs hst ht hx hx'
    rcases le_total t (G.t n) with h₁|h₁
    · exact (ha _ _ _ hs hst h₁ hx hx').trans (le_add_of_nonneg_right (hE₀ _))
    rcases le_total (G.t n) s with h₂|h₂
    · exact (he' _ _ _ h₂ hst ht hx hx').trans (le_add_of_nonneg_left (hA₀ _))
    exact (norm_sub_le_norm_sub_add_norm_sub (U s x) (U (G.t n) x) (U t x)).trans
      (add_le_add (ha _ _ _ hs h₂ le_rfl hx (h₁.trans hx'))
        (he' _ _ _ le_rfl h₁ ht (hx.trans h₂) hx'))

/-- From the actual finite dynamics; even zero-duration rows and coincident
fronts are allowed. The number of interactions does not enter the bound. -/
theorem envelope (hg : 1 < γ) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
      {b δ C S B M h : ℝ} {m : ℕ} {r : Run G ι γ 1 δ C S K m} {U : Path},
      0 < b → 0 ≤ S → 0 ≤ h → r.Fast b →
      G.Evolves γ δ M B S K (reference γ) U →
      ∃ A : ℝ → ℝ, Integrable A (dx 1) ∧ (∀ x, 0 ≤ A x) ∧
        (∫ x, A x ∂dx 1) ≤ D * rate γ b S * (h * r.total) ∧
        ∀ x ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 8, t-wallTime γ b x ∈ Icc 0 h →
          ‖U (wallTime γ b x) x - U t x‖ ≤ A x := by
  obtain ⟨D,hD,hd⟩ := jump_bound hg hK
  refine ⟨D,hD,?_⟩
  intro G ι _ _ b δ C S B M h m r U hb hS hh hf he
  obtain ⟨A,hA,hA₀,hA',ha⟩ := cumulative hg hb hS hh hf hD.le
    (fun k hk j => hd j (r.accuracy k hk j)) he (G.N+1) le_rfl
  refine ⟨A,hA,hA₀,hA'.trans ?_,?_⟩
  · have hc := chi_pos hg b
    have hr : 0 ≤ rate γ b S := by unfold rate; positivity
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD.le hr)
    have ht : (∑ i, r.w i) ≤ r.total :=
      (r.tr.order.cutoff_mass r.w r.gen r.nonneg r.coeff r.small r.born r.zero r.cost r.growth).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hh)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (potential_mem r hh b _ i).2 (r.nonneg i)
  intro x hx t ht ht'
  have hc := chi_pos hg b
  have hw : 0 ≤ wallTime γ b x :=
    add_nonneg (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.mpr hx.2.le))
  exact ha _ _ _ hw (sub_nonneg.mp ht'.1) (by rw [he.2.2.2.1]; exact ht.2.le)
    le_rfl (by linarith [ht'.2])

end Glass.Evolution12.Run.Swept

