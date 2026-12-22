import SweptLayer12
import Transverse12

/-! Section 4.1 for arbitrary transverse graphs, directly on a Run.
Require the derivative inequality only on each occupied flight. No
regularity of a global parametrisation of all portions is needed. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped NNReal
namespace Glass.Evolution12.Run.Graph
open Green12
open Swept (cap cap_mem front_diff jump_bound)
variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ X δ C S D B M h κ L : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
  {r : Run G ι γ X δ C S K m} {U : Path} {k : ℕ} {Γ : ℝ → ℝ}

def Secants (G : FrontHistory) (Γ : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ k ≤ G.N, ∀ j : Fin (G.b k).m,
    ∀ s ∈ Icc (G.t k) (G.t (k+1)), ∀ t ∈ Icc (G.t k) (G.t (k+1)), s ≤ t →
      κ*(t-s) ≤ (t-Γ (slabPos (G.b k) t j)) - (s-Γ (slabPos (G.b k) s j))

def Slope (G : FrontHistory) (Γ : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ k ≤ G.N, ∀ j : Fin (G.b k).m,
    let Y := fun t => Γ (slabPos (G.b k) t j)
    (∃ W : ℝ≥0, LipschitzOnWith W Y (Icc (G.t k) (G.t (k+1)))) ∧
    ∀ᵐ t ∂volume.restrict (Icc (G.t k) (G.t (k+1))),
      ∃ v, HasDerivAt Y v t ∧ κ ≤ 1-v

theorem Slope.secants (hf : Slope G Γ κ) : Secants G Γ κ := by
  intro k hk j s hs t ht hst
  let Y := fun t => Γ (slabPos (G.b k) t j)
  have hsub : Icc s t ⊆ Icc (G.t k) (G.t (k+1)) := Icc_subset_Icc hs.1 ht.2
  have hsub' : uIcc s t ⊆ Icc (G.t k) (G.t (k+1)) := by rwa [uIcc_of_le hst]
  obtain ⟨⟨W,hW⟩,hd⟩ := hf k hk j
  have hF := (LipschitzWith.id.lipschitzOnWith.mono hsub').absolutelyContinuousOnInterval.sub
    (hW.mono hsub').absolutelyContinuousOnInterval
  have hl : (fun _ => κ) ≤ᵐ[volume.restrict (Icc s t)] deriv (id-Y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hd] with x hx
    obtain ⟨v,hv,hκ⟩ := hx
    rw [((hasDerivAt_id x).sub hv).deriv]
    exact hκ
  have hi := intervalIntegral.integral_mono_ae_restrict hst intervalIntegrable_const
    hF.intervalIntegrable_deriv hl
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm,hF.integral_deriv_eq_sub] at hi
  exact hi

theorem Secants.shift (hf : Secants G Γ κ) (h : ℝ) :
    Secants G (fun x => Γ x-h) κ := by
  intro k hk j s hs t ht hst
  linarith only [hf k hk j s hs t ht hst]

def height (Γ : ℝ → ℝ) (h : ℝ) (a : SlabData) (j : Fin a.m) (t : ℝ) :=
  cap h (t-Γ (slabPos a t j))

theorem increasing (hb : 0 < κ) (hf : Secants G Γ κ) (hk : k ≤ G.N)
    (j : Fin (G.b k).m) :
    MonotoneOn (height Γ h (G.b k) j) (Icc (G.t k) (G.t (k+1))) := by
  intro s hs t ht hst
  exact max_le_max le_rfl (min_le_min (sub_nonneg.mp
    ((mul_nonneg hb.le (sub_nonneg.mpr hst)).trans (hf k hk j s hs t ht hst))) le_rfl)

theorem row_time (r : Run G ι γ X δ C S K m) (hk : k ≤ G.N) : G.t k ≤ G.t (k+1) :=
  r.time (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)

def rise (Γ : ℝ → ℝ) (h : ℝ) (G : FrontHistory) (k : ℕ) (j : Fin (G.b k).m) :=
  height Γ h (G.b k) j (G.t (k+1)) - height Γ h (G.b k) j (G.t k)

theorem sweep (r : Run G ι γ X δ C S K m) (hb : 0 < κ) (hS : 0 ≤ S)
    (hf : Secants G Γ κ) (hk : k ≤ G.N) (j : Fin (G.b k).m) :
    ∃ a : ℝ, ∀ t ∈ Icc (G.t k) (G.t (k+1)),
      t-Γ (slabPos (G.b k) t j) ∈ Icc 0 h →
      slabPos (G.b k) t j ∈ Icc a (a + (S/κ) * rise Γ h G k j) := by
  let X := fun t => slabPos (G.b k) t j
  let A := {x | ∃ t ∈ Icc (G.t k) (G.t (k+1)), t-Γ (X t) ∈ Icc 0 h ∧ X t = x}
  let L := (S/κ) * rise Γ h G k j
  have hi := increasing (h := h) hb hf hk j
  have he (t : ℝ) (ht : t-Γ (X t) ∈ Icc 0 h) :
      height Γ h (G.b k) j t = t-Γ (X t) :=
    (congrArg (max (0:ℝ)) (min_eq_left ht.2)).trans (max_eq_right ht.1)
  have hd {s t : ℝ} (hs : s ∈ Icc (G.t k) (G.t (k+1))) (ht : t ∈ Icc (G.t k) (G.t (k+1)))
      (hs' : s-Γ (X s) ∈ Icc 0 h) (ht' : t-Γ (X t) ∈ Icc 0 h)
      (hst : s ≤ t) : |X t - X s| ≤ L := by
    have hp := hf k hk j s hs t ht hst
    have hd : κ*(t-s) ≤ rise Γ h G k j := by
      refine hp.trans ?_
      change (t-Γ (X t))-(s-Γ (X s)) ≤ _
      rw [← he t ht',← he s hs']
      exact sub_le_sub (hi ht (right_mem_Icc.mpr (row_time r hk)) ht.2) (hi (left_mem_Icc.mpr (row_time r hk)) hs hs.1)
    have hx : |X t-X s| ≤ S*(t-s) := by
      unfold X slabPos
      rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hst)]
      exact mul_le_mul_of_nonneg_right (r.speed k hk j).1 (sub_nonneg.mpr hst)
    unfold L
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


def potential (r : Run G ι γ X δ C S K m) (Γ : ℝ → ℝ) (h : ℝ) (k : ℕ) (i : ι) : ℝ :=
  if k < r.tr.birth i then 0 else if k < r.tr.death i ∧ k ≤ G.N then
    cap h (G.t k - Γ (G.position k (G.t k) (r.tr.order.pos k i))) else h

def totalHeight (r : Run G ι γ X δ C S K m) (Γ : ℝ → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  ∑ i, potential r Γ h k i * r.w i

theorem potential_mem (r : Run G ι γ X δ C S K m) (hh : 0 ≤ h) (Γ : ℝ → ℝ) (k : ℕ) (i : ι) :
    potential r Γ h k i ∈ Icc 0 h := by
  unfold potential
  split_ifs
  · exact left_mem_Icc.mpr hh
  · exact cap_mem hh _
  · exact right_mem_Icc.mpr hh

theorem rise_le (hh : 0 ≤ h) (hk : k ≤ G.N) (j : Fin (G.b k).m)
    (i : ι) (hi : i ∈ r.occ k j.val) :
    rise Γ h G k j ≤ potential r Γ h (k+1) i - potential r Γ h k i := by
  obtain ⟨hb,hd,he⟩ := r.mem_occ.mp hi
  have hp : potential r Γ h k i = height Γ h (G.b k) j (G.t k) := by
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

theorem gain_nonneg (hb : 0 < κ) (hh : 0 ≤ h) (hf : Secants G Γ κ)
    (hk : k ≤ G.N) (i : ι) : 0 ≤ potential r Γ h (k+1) i - potential r Γ h k i := by
  by_cases hi : k < r.tr.birth i
  · rw [show potential r Γ h k i = 0 by simp [potential,hi],sub_zero]
    exact (potential_mem r hh Γ _ i).1
  by_cases hd : k < r.tr.death i
  · have hv := r.valid k hk i (not_lt.mp hi) hd
    let j := (⟨_,hv⟩ : Fin (G.b k).m)
    have hm : i ∈ r.occ k j.val := r.mem_occ.mpr ⟨not_lt.mp hi,hd,rfl⟩
    exact (sub_nonneg.mpr (increasing hb hf hk j (left_mem_Icc.mpr (row_time r hk)) (right_mem_Icc.mpr (row_time r hk)) (row_time r hk))).trans (rise_le hh hk j i hm)
  have he : potential r Γ h (k+1) i = h := by
    simp [potential,show ¬ k+1 < r.tr.birth i by omega,show ¬ k+1 < r.tr.death i by omega]
  rw [he]
  exact sub_nonneg.mpr (potential_mem r hh Γ k i).2

theorem row_growth (hb : 0 < κ) (hh : 0 ≤ h) (hf : Secants G Γ κ) (hk : k ≤ G.N) :
    (∑ j, rise Γ h G k j * size ((G.b k).f j)) ≤
      totalHeight r Γ h (k+1) - totalHeight r Γ h k := by
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (G.b k).m)))
      (fun j : Fin (G.b k).m => r.occ k j.val) := by
    intro j _ l _ hne
    exact Finset.disjoint_left.mpr fun _ hj hl =>
      hne (Fin.ext ((r.mem_occ.mp hj).2.2.symm.trans (r.mem_occ.mp hl).2.2))
  let w (i : ι) := (potential r Γ h (k+1) i - potential r Γ h k i) * r.w i
  calc
    _ ≤ ∑ j : Fin (G.b k).m, ∑ i ∈ r.occ k j.val, w i := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [r.exactSize k hk,Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (rise_le hh hk j i hi) (r.nonneg i)
    _ ≤ ∑ i, w i := by
      rw [← Finset.sum_biUnion hd]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (gain_nonneg (r := r) hb hh hf hk i) (r.nonneg i)
    _ = _ := by simp only [w,totalHeight,sub_mul,Finset.sum_sub_distrib]


theorem row_envelope (hb : 0 < κ) (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hf : Secants G Γ κ) (hk : k ≤ G.N) (hD : 0 ≤ D)
    (hd : ∀ j : Fin (G.b k).m,
      ‖slabState γ (G.b k) (j.val+1)-slabState γ (G.b k) j.val‖ ≤ D * size ((G.b k).f j))
    (he : G.Evolves γ δ M B S K (reference γ) U) :
    ∃ A : ℝ → ℝ, Integrable A (dx L) ∧ (∀ x, 0 ≤ A x) ∧
      (∫ x, A x ∂dx L) ≤ D * (S/κ) * (totalHeight r Γ h (k+1) - totalHeight r Γ h k) ∧
      ∀ x s t : ℝ, G.t k ≤ s → s ≤ t → t ≤ G.t (k+1) →
        Γ x ≤ s → t ≤ Γ x+h → ‖U s x-U t x‖ ≤ A x := by
  have hr : 0 ≤ (S/κ) := by positivity
  choose a ha using fun j => sweep (h := h) r hb hS hf hk j
  let I (j : Fin (G.b k).m) := Icc (a j) (a j + (S/κ) * rise Γ h G k j)
  let F (j : Fin (G.b k).m) := (I j).indicator (fun _ => D * size ((G.b k).f j))
  have hi (j) (_ : j ∈ Finset.univ) : Integrable (F j) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hn (j x) : 0 ≤ F j x :=
    indicator_nonneg (fun _ _ => mul_nonneg hD (sizes _).1) x
  have ht := integrable_finsetSum _ hi
  have hnn (x : ℝ) : 0 ≤ ∑ j, F j x := Finset.sum_nonneg fun j _ => hn j x
  refine ⟨fun x => ∑ j, F j x,ht.integrableOn,hnn,?_,?_⟩
  · refine (setIntegral_le_integral ht (ae_of_all _ hnn)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (row_growth (r := r) hb hh hf hk) (mul_nonneg hD hr)))
    rw [integral_finsetSum _ hi,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => le_of_eq ?_
    have hp : 0 ≤ rise Γ h G k j :=
      sub_nonneg.mpr (increasing hb hf hk j (left_mem_Icc.mpr (row_time r hk)) (right_mem_Icc.mpr (row_time r hk)) (row_time r hk))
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


theorem cumulative (hb : 0 < κ) (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hf : Secants G Γ κ) (hD : 0 ≤ D)
    (hd : ∀ k ≤ G.N, ∀ j : Fin (G.b k).m,
      ‖slabState γ (G.b k) (j.val+1)-slabState γ (G.b k) j.val‖ ≤ D * size ((G.b k).f j))
    (he : G.Evolves γ δ M B S K (reference γ) U) (n : ℕ) (hn : n ≤ G.N+1) :
    ∃ A : ℝ → ℝ, Integrable A (dx L) ∧ (∀ x, 0 ≤ A x) ∧
      (∫ x, A x ∂dx L) ≤ D * (S/κ) * totalHeight r Γ h n ∧
      ∀ x s t : ℝ, 0 ≤ s → s ≤ t → t ≤ G.t n →
        Γ x ≤ s → t ≤ Γ x+h → ‖U s x-U t x‖ ≤ A x := by
  induction n with
  | zero =>
    have hr : 0 ≤ (S/κ) := by positivity
    refine ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,?_,?_⟩
    · rw [integral_zero]
      exact mul_nonneg (mul_nonneg hD hr) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (potential_mem r hh Γ 0 i).1 (r.nonneg i))
    intro x s t hs hst ht _ _
    rw [r.start] at ht
    simp [le_antisymm hst (ht.trans hs)]
  | succ n ih =>
    have hk : n ≤ G.N := by omega
    obtain ⟨A,hA,hA₀,hA',ha⟩ := ih (by omega)
    obtain ⟨E,hE,hE₀,hE',he'⟩ := row_envelope (r := r) (L := L) hb hS hh hf hk hD (hd n hk) he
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

theorem envelope (hg : 1 < γ) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
      {X δ C S B M h κ L : ℝ} {m : ℕ} (r : Run G ι γ X δ C S K m)
      {U : Path} {Γ : ℝ → ℝ}, 0 < κ → 0 ≤ S → 0 ≤ h → Secants G Γ κ →
      (∀ x ∈ Ioo 0 L, Γ x ∈ Icc 0 8) →
      G.Evolves γ δ M B S K (reference γ) U →
      ∃ A : ℝ → ℝ, Integrable A (dx L) ∧ (∀ x, 0 ≤ A x) ∧
        (∫ x, A x ∂dx L) ≤ D * (S/κ) * (2*h * r.total) ∧
        ∀ x ∈ Ioo (0:ℝ) L, ∀ t ∈ Ioo (0:ℝ) 8, |t-Γ x| ≤ h →
          ‖U (Γ x) x - U t x‖ ≤ A x := by
  obtain ⟨D,hD,hd⟩ := jump_bound hg hK
  refine ⟨D,hD,?_⟩
  intro G ι _ _ X δ C S B M h κ L m r U Γ hb hS hh hf hΓ he
  have hh' : 0 ≤ 2*h := by positivity
  obtain ⟨A,hA,hA₀,hA',ha⟩ := cumulative (r := r) (L := L) hb hS hh' (hf.shift h) hD.le
    (fun k hk j => hd j (r.accuracy k hk j)) he (G.N+1) le_rfl
  refine ⟨A,hA,hA₀,hA'.trans ?_,?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD.le (div_nonneg hS hb.le))
    have ht : (∑ i, r.w i) ≤ r.total :=
      (r.tr.order.cutoff_mass r.w r.gen r.nonneg r.coeff r.small r.born r.zero r.cost r.growth).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hh')
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (potential_mem r hh' _ _ i).2 (r.nonneg i)
  intro x hx t ht ht'
  have h₁ := hΓ x hx
  rcases le_total (Γ x) t with h|h
  · exact ha _ _ _ h₁.1 h (by rw [he.2.2.2.1]; exact ht.2.le)
      (sub_le_self _ hh) (by linarith only [(abs_le.mp ht').2])
  rw [norm_sub_rev]
  exact ha _ _ _ ht.1.le h (by rw [he.2.2.2.1]; exact h₁.2)
    (by linarith only [(abs_le.mp ht').1]) (by linarith only [hh])

end Glass.Evolution12.Run.Graph
