import Shock12
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! §5. Piecewise affine motion of the surviving initial shock on [0,2].
Rows may have zero duration. The interpolant agrees with every row at
a multiple meeting, irrespective of the row chosen to define its value. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12 StartRow12
variable {γ δ ε C X D b r l u : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
  {a : SlabData} {Y : ℝ → ℝ}

namespace Base
variable (h : x.Base γ δ ε C X K B)

def velocity (i : h.book.Key) (k : ℕ) := x.G.velocity k (h.labels.loc k i)

def Alive (i : h.book.Key) : Prop :=
  h.labels.birth i = 0 ∧ ∀ k ≤ x.n, x.t k ≤ 2 → 0 < h.labels.weight i k

def OnRow (i : h.book.Key) (Y : ℝ → ℝ) : Prop :=
  ∀ k ≤ x.n, ∀ t ∈ Icc (0:ℝ) 2, t ∈ Icc (x.t k) (x.t (k+1)) → Y t = h.path i k t

theorem cover_two (hend : x.t (x.n+1) = 8) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2)
    (h0 : x.t 0 = 0) : ∃ k ≤ x.n, t ∈ Icc (x.t k) (x.t (k+1)) := by
  obtain ⟨k,hk,he⟩ := partition_cover x.t (Nat.succ_pos x.n)
    (show t ∈ Icc (x.t 0) (x.t (x.n+1)) by
      rw [h0,hend]; exact ⟨ht.1,ht.2.trans (by norm_num)⟩)
  exact ⟨k,Nat.le_of_lt_succ hk,he⟩

variable {h} {i : h.book.Key}

theorem Alive.join (p : h.Alive i) (k : ℕ) (hk : k < x.n) (ht : x.t (k+1) ≤ 2) :
    h.path i (k+1) (x.t (k+1)) = h.path i k (x.t (k+1)) := by
  have hb : h.labels.birth i ≤ k := p.1.trans_le (Nat.zero_le _)
  have hp := p.2 (k+1) hk ht
  have hp' := hp.trans_le (h.labels.decreasing i (Nat.le_succ k))
  have hv : h.labels.loc k i < (x.b k).m := h.record.rows.valid hk.le hb hp'
  have hf := (h.labels.moves k hk _ (h.labels.retained hk hb hp)).1
  have he : h.labels.loc (k+1) i = (x.s k).shift (h.labels.loc k i) := by
    simp only [Transfers.loc,site,ite_eq_left hb]; rfl
  unfold path
  rw [he]
  exact (h.record.rows.matchPos k hk ⟨_,hv⟩ hf).trans (by simp [FrontHistory.position,G,hv])

theorem Alive.overlap (p : h.Alive i) (t : ℝ) (ht : t ≤ 2)
    (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ x.n)
    (hj : t ≤ x.t (j+1)) (hu : x.t k ≤ t) : h.path i j t = h.path i k t := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hle ih =>
    have he : x.t (k+1) = t := le_antisymm hu (hj.trans
      (h.order (show j+1 ≤ x.n+1 by omega) (show k+1 ≤ x.n+1 by omega)
        (Nat.succ_le_succ hle)))
    have heq := p.join k hk (hu.trans ht)
    rw [he] at heq
    exact (ih (Nat.le_of_succ_le hk) ((h.rows k (Nat.le_of_succ_le hk)).time.trans hu)).trans
      heq.symm

theorem Alive.interpolate (p : h.Alive i) (hend : x.t (x.n+1) = 8) :
    ∃ Y, h.OnRow i Y := by
  classical
  choose k hk hs using fun t : Icc (0:ℝ) 2 => cover_two hend _ t.property h.start
  refine ⟨fun t => if ht : t ∈ Icc (0:ℝ) 2 then h.path i (k ⟨t,ht⟩) t else 0,?_⟩
  intro j hj t ht ht'
  simp only [dite_eq_left ht]
  let z : Icc (0:ℝ) 2 := ⟨t,ht⟩
  rcases le_total (k z) j with h|h
  · exact p.overlap t ht.2 _ _ h hj (hs z).2 ht'.1
  exact (p.overlap t ht.2 _ _ h (hk z) ht'.2 (hs z).1).symm

theorem OnRow.speed (hp : h.OnRow i Y) (hend : x.t (x.n+1) = 8)
    (hv : ∀ k ≤ x.n, x.t k ≤ 2 → h.velocity i k ∈ Icc l u) :
    Marker12.Speed 2 l u Y := by
  have one (k : ℕ) (hk : k ≤ x.n) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
      (ht : t ≤ 2) (h₁ : x.t k ≤ s) (h₂ : t ≤ x.t (k+1)) :
      l*(t-s) ≤ Y t - Y s ∧ Y t - Y s ≤ u*(t-s) := by
    rw [hp k hk t ⟨hs.trans hst,ht⟩ ⟨h₁.trans hst,h₂⟩,
      hp k hk s ⟨hs,hst.trans ht⟩ ⟨h₁,hst.trans h₂⟩]
    have he : h.path i k t = h.path i k s + (t-s)*h.velocity i k := x.G.position_eq _ _ _ _
    rw [he,add_sub_cancel_left,mul_comm (t-s)]
    obtain ⟨hl,hu⟩ := hv k hk (h₁.trans (hst.trans ht))
    exact ⟨mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hst),
      mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hst)⟩
  have all (k : ℕ) (hk : k ≤ x.n+1) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
      (ht : t ≤ 2) (h₂ : t ≤ x.t k) :
      l*(t-s) ≤ Y t - Y s ∧ Y t - Y s ≤ u*(t-s) := by
    induction k generalizing s t with
    | zero =>
      rw [h.start] at h₂
      simp [le_antisymm hst (h₂.trans hs)]
    | succ k ih =>
      have hn := Nat.le_of_succ_le_succ hk
      have hkn := hn.trans (Nat.le_succ _)
      rcases le_total t (x.t k) with h|h
      · exact ih hkn s t hs hst ht h
      rcases le_total (x.t k) s with g|g
      · exact one k hn s t hs hst ht g h₂
      obtain ⟨hl,hu⟩ := ih hkn s (x.t k) hs g (h.trans ht) le_rfl
      obtain ⟨hl',hu'⟩ := one k hn (x.t k) t (hs.trans g) h ht le_rfl h₂
      exact ⟨by linarith only [hl,hl'],by linarith only [hu,hu']⟩
  intro s hs t ht hst
  exact all (x.n+1) le_rfl s t hs.1 hst ht.2 (by rw [hend]; linarith only [ht.2])

theorem OnRow.derivative (hp : h.OnRow i Y) (hend : x.t (x.n+1) = 8) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 2), ∃ k ≤ x.n, t ∈ Ioo (x.t k) (x.t (k+1)) ∧
      HasDerivAt Y (h.velocity i k) t := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  have he : ∀ᵐ t : ℝ, t ∉ Set.range x.t :=
    ae_iff.mpr (by simpa [Set.range] using (Set.countable_range x.t).measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae he] with t ht hn
  obtain ⟨k,hk,hs⟩ := cover_two hend t (Ioo_subset_Icc_self ht) h.start
  have h₁ := lt_of_le_of_ne hs.1 (fun e => hn ⟨k,e⟩)
  have h₂ := lt_of_le_of_ne hs.2 (fun e => hn ⟨k+1,e.symm⟩)
  refine ⟨k,hk,⟨h₁,h₂⟩,?_⟩
  have eq : Y =ᶠ[𝓝 t] fun s => h.path i k 0 + s*h.velocity i k := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2,Icc_mem_nhds h₁ h₂] with s ha hb
    rw [hp k hk s ha hb]
    have he' : h.path i k s = h.path i k 0 + (s-0)*h.velocity i k := x.G.position_eq _ _ _ _
    rwa [sub_zero] at he'
  exact ((hasDerivAt_mul_const (h.velocity i k)).const_add _).congr_of_eventuallyEq eq

end Base

/-- Secant form of (5.4), stable under pointwise convergence. -/
structure MainMotion (γ b r : ℝ) (Y : ℝ → ℝ) : Prop where
  coarse : Marker12.Speed 2 (3/4) (5/4) Y
  band : Marker12.Speed 2 (chi γ b-7*r) (chi γ b+7*r) Y

theorem MainMotion.lip (h : MainMotion γ b r Y) :
    LipschitzOnWith 2 Y (Icc 0 2) := by
  have aux (s t) (hs : s ∈ Icc (0:ℝ) 2) (ht : t ∈ Icc (0:ℝ) 2) (hst : s ≤ t) :
      dist (Y t) (Y s) ≤ (↑(2:ℝ≥0) : ℝ)*dist t s := by
    obtain ⟨hl,hu⟩ := h.coarse s hs t ht hst
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),abs_le]
    norm_num
    constructor <;> linarith only [hl,hu,hst]
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
  rcases le_total s t with h|h
  · exact aux _ _ hs ht h
  rw [dist_comm,dist_comm t s]
  exact aux _ _ ht hs h

theorem MainMotion.shift (h : MainMotion γ b r Y) (a : ℝ) :
    MainMotion γ b r (fun t => Y t-a) := by
  constructor
  · intro s hs t ht hst
    simpa only [sub_sub_sub_cancel_right] using h.coarse s hs t ht hst
  intro s hs t ht hst
  simpa only [sub_sub_sub_cancel_right] using h.band s hs t ht hst

theorem MainMotion.speed (h : MainMotion γ b r Y) (hr : 7*r ≤ b/32) :
    Marker12.Speed (4/3) (chi γ b-b/32) (chi γ b+b/32) Y := by
  have sub : Icc (0:ℝ) (4/3) ⊆ Icc (0:ℝ) 2 := Icc_subset_Icc le_rfl (by norm_num)
  intro s hs t ht hst
  obtain ⟨hl,hu⟩ := h.band _ (sub hs) _ (sub ht) hst
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [hr]) (sub_nonneg.mpr hst)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hr]) (sub_nonneg.mpr hst))⟩

theorem MainMotion.ae (h : MainMotion γ b r Y) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 2), ∃ v, HasDerivAt Y v t ∧
      v ∈ Icc (3/4:ℝ) (5/4) ∧ |v-chi γ b| ≤ 7*r := by
  have hac : AbsolutelyContinuousOnInterval Y 0 2 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 2)
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    exact h.lip
  rw [← restrict_Ioo_eq_restrict_Icc,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t hd ht
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hd
  have ht' := (hd (Ioo_subset_Icc_self ht)).hasDerivAt
  have estimate {l u} (hv : Marker12.Speed 2 l u Y) : deriv Y t ∈ Icc l u := by
    have hl : MonotoneOn (fun x => Y x - l*x) (Icc 0 2) := by
      intro s hs y hy hsy
      linarith only [(hv s hs y hy hsy).1]
    have hu : MonotoneOn (fun x => u*x - Y x) (Icc 0 2) := by
      intro s hs y hy hsy
      linarith only [(hv s hs y hy hsy).2]
    have h₁ : 0 ≤ deriv (Y - (fun x => l*x)) t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hl.derivWithin_nonneg
    have h₂ : 0 ≤ deriv ((fun x => u*x) - Y) t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hu.derivWithin_nonneg
    rw [(ht'.sub (hasDerivAt_const_mul l)).deriv] at h₁
    rw [((hasDerivAt_const_mul u).sub ht').deriv] at h₂
    exact ⟨sub_nonneg.mp h₁,sub_nonneg.mp h₂⟩
  refine ⟨_,ht',estimate h.coarse,?_⟩
  obtain ⟨hl,hu⟩ := estimate h.band
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

namespace Complete
variable (p : x.Complete γ δ ε C X K B m a)

/-- The curve and all the finite row witnesses use one and the same key. -/
structure MainPath (j : Fin (x.b 0).m) (b r : ℝ) (Y : ℝ → ℝ) : Prop where
  alive : p.walk.Alive (p.walk.key j)
  through : p.walk.OnRow (p.walk.key j) Y
  start : Y 0 = slabPos (x.b 0) 0 j
  motion : MainMotion γ b r Y
  rows : ∀ k ≤ x.n, x.t k ≤ 2 → ∃ l : Fin (x.b k).m,
    p.walk.labels.loc k (p.walk.key j) = l.val ∧
    orientation ((x.b k).f l) = -1 ∧ |size ((x.b k).f l)-b| ≤ 2*r ∧
    ‖(x.b k).p (l.val+1)-base γ‖ ≤ r ∧
    |(x.b k).s l-chi γ b| ≤ 7*r ∧
    ∀ t ∈ Icc (0:ℝ) 2, t ∈ Icc (x.t k) (x.t (k+1)) → Y t = slabPos (x.b k) t l

theorem from_rows (j : Fin (x.b 0).m)
    (hrows : ∀ k ≤ x.n, x.t k ≤ 2 →
      0 < p.walk.labels.weight (p.walk.key j) k ∧
      ∃ l : Fin (x.b k).m, p.walk.labels.loc k (p.walk.key j) = l.val ∧
        orientation ((x.b k).f l) = -1 ∧ |size ((x.b k).f l)-b| ≤ 2*r ∧
        ‖(x.b k).p (l.val+1)-base γ‖ ≤ r ∧ |(x.b k).s l-chi γ b| ≤ 7*r) :
    ∃ Y, p.MainPath j b r Y := by
  have alive : p.walk.Alive (p.walk.key j) :=
    ⟨(p.walk.key_data j).1,fun k hk ht => (hrows k hk ht).1⟩
  obtain ⟨Y,hY⟩ := alive.interpolate p.endtime
  have step (k) (hk : k ≤ x.n) (ht : x.t k ≤ 2) := (hrows k hk ht).2
  have bound (k) (hk : k ≤ x.n) (ht : x.t k ≤ 2) :
      p.walk.velocity (p.walk.key j) k ∈ Icc (3/4:ℝ) (5/4) ∧
      p.walk.velocity (p.walk.key j) k ∈ Icc (chi γ b - 7*r) (chi γ b+7*r) := by
    obtain ⟨l,hl,ho,_,_,hv⟩ := step k hk ht
    have he : p.walk.velocity (p.walk.key j) k = (x.b k).s l := by
      simp [Base.velocity,hl,FrontHistory.velocity,G]
    rw [he]
    refine ⟨((p.walk.rows k hk).legal l).2.2.1.2.2.1
      (jump_data (p.walk.rows k hk).legal l ho).1,?_⟩
    obtain ⟨hl,hu⟩ := abs_le.mp hv
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  refine ⟨Y,alive,hY,?_,⟨hY.speed p.endtime (fun k hk ht => (bound k hk ht).1),
    hY.speed p.endtime (fun k hk ht => (bound k hk ht).2)⟩,?_⟩
  · have hi := (p.walk.rows 0 (Nat.zero_le _)).time
    rw [p.walk.start] at hi
    exact (hY 0 (Nat.zero_le _) 0 (by norm_num) ⟨p.walk.start.le,hi⟩).trans
      (p.walk.launch j).2.2
  intro k hk ht
  obtain ⟨l,hl,ho,hm,hf,hv⟩ := step k hk ht
  refine ⟨l,hl,ho,hm,hf,hv,?_⟩
  intro t ht ht'
  rw [hY k hk t ht ht']
  simp [Base.path,hl,FrontHistory.position,G]

theorem main_path (H : Box γ D ε K)
    (j : Fin (x.b 0).m) (hdir : orientation ((x.b 0).f j) = -1)
    (hpos : 2 ≤ slabPos (x.b 0) 0 j)
    (hb : b ∈ Icc (0:ℝ) (1/8)) (hr : r ≤ 1/16) (hd : δ ≤ r)
    (hleak : leakage C (x.b 0) ≤ r)
    (ha : frontCost D C (x.b 0) j.val ≤ r) (hu : rearCost C (x.b 0) j.val ≤ r)
    (hw : |size ((x.b 0).f j) - b| ≤ r) (hgap : 2*r < b) :
    ∃ Y, p.MainPath j b r Y := by
  have hs : 8*C*mass (x.b 0) ≤ 1 := by
    obtain ⟨u,he⟩ := p.first
    rw [he]
    exact p.small
  have hbig : leakage C (x.b 0) < size ((x.b 0).f j) := by
    linarith only [hleak,hgap,(abs_le.mp hw).1]
  have alive : p.walk.Alive (p.walk.key j) :=
    ⟨(p.walk.key_data j).1,fun k hk ht =>
      (p.walk.main_wave p.selected p.coeff.le hs j hdir hpos hbig k hk ht).1⟩
  refine p.from_rows j ?_
  intro k hk ht
  obtain ⟨l,hl,ho,hw',hf,hv⟩ := p.walk.actual_speed p.selected H H.gas p.coeff.le hs
    j hdir hpos k hk ht hb hr hd hleak ha hu hw hgap
  exact ⟨alive.2 k hk ht,l,hl,ho,hw',hf.trans ha,hv⟩

theorem MainPath.ae {j} (pY : p.MainPath j b r Y) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 2), ∃ k ≤ x.n, t ∈ Ioo (x.t k) (x.t (k+1)) ∧
      ∃ l : Fin (x.b k).m, p.walk.labels.loc k (p.walk.key j) = l.val ∧
      Y t = slabPos (x.b k) t l ∧ HasDerivAt Y ((x.b k).s l) t ∧
      |(x.b k).s l-chi γ b| ≤ 7*r := by
  filter_upwards [pY.through.derivative p.endtime,ae_restrict_mem measurableSet_Icc] with t hd ht
  obtain ⟨k,hk,hi,hv⟩ := hd
  obtain ⟨l,hl,_,_,_,hs,hrow⟩ := pY.rows k hk (hi.1.le.trans ht.2)
  exact ⟨k,hk,hi,l,hl,hrow t ht (Ioo_subset_Icc_self hi),
    by simpa [Base.velocity,hl,FrontHistory.velocity,G] using hv,hs⟩

end Complete

namespace MainMotion
variable {F : ℕ → ℝ → ℝ}

theorem limit (hf : ∀ n, MainMotion γ b r (F n)) (ht : ∀ t ∈ Icc (0:ℝ) 2,
    Tendsto (fun n => F n t) atTop (𝓝 (Y t))) : MainMotion γ b r Y :=
  ⟨launch_speed_limit (fun n => (hf n).coarse) ht,
    launch_speed_limit (fun n => (hf n).band) ht⟩

open BoundedContinuousFunction in
/-- Compactness of paths from varying histories and meshes. -/
theorem compact (hf : ∀ n, MainMotion γ b r (F n)) (h₀ : ∀ n, |F n 0-3| ≤ 1/2) :
    ∃ (σ : ℕ → ℕ) (Y : ℝ → ℝ), StrictMono σ ∧
      TendstoUniformlyOn (F ∘ σ) Y atTop (Icc (0:ℝ) 2) ∧ MainMotion γ b r Y := by
  let I := Icc (0:ℝ) 2
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let M : ℕ → I →ᵇ ℝ := fun n => mkOfCompact ⟨I.domRestrict (F n),
    continuousOn_iff_continuous_domRestrict.mp (hf n).lip.continuousOn⟩
  have hb : ∀ f : I →ᵇ ℝ, ∀ t, f ∈ Set.range M → f t ∈ Icc (0:ℝ) 6 := by
    rintro _ t ⟨n,rfl⟩
    change F n t.val ∈ Icc (0:ℝ) 6
    obtain ⟨hl,hu⟩ := (hf n).coarse 0 (by norm_num) _ t.property t.property.1
    constructor
    · linarith only [hl,(abs_le.mp (h₀ n)).1,t.property.1]
    linarith only [hu,(abs_le.mp (h₀ n)).2,t.property.2]
  have he : Equicontinuous ((↑) : Set.range M → I → ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => 2*t)
      (by simpa using (show Continuous (fun t : ℝ => 2*t) by fun_prop).tendsto 0) _ ?_
    rintro s t ⟨_,n,rfl⟩
    change dist (F n s.val) (F n t.val) ≤ (2:ℝ) * dist s.val t.val
    simpa using (hf n).lip.dist_le_mul s.val s.property t.val t.property
  obtain ⟨Z,_,σ,hσ,hz⟩ := (arzela_ascoli _ isCompact_Icc _ hb he).tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  let Y := fun t : ℝ => if h : t ∈ I then Z ⟨t,h⟩ else 0
  have hu : TendstoUniformlyOn (F ∘ σ) Y atTop I := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with n hn t ht
    simp only [Y,dite_eq_left ht]
    exact (dist_coe_le_dist (f := Z) (g := M (σ n)) ⟨t,ht⟩).trans_lt
      ((dist_comm _ _).trans_lt hn)
  exact ⟨σ,Y,hσ,hu,limit (fun n => hf (σ n)) (fun t ht => hu.tendsto_at ht)⟩

/-- Undo the spatial translation. This step uses vanishing placement
errors independently of the error in the velocity law. -/
theorem normalized (hf : ∀ n, MainMotion γ b r (F n))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hh : ∀ n, η n ≤ 1/2)
    (h₀ : ∀ n, |F n 0-3| ≤ η n) :
    ∃ (σ : ℕ → ℕ) (Y : ℝ → ℝ), StrictMono σ ∧
      TendstoUniformlyOn (F ∘ σ) Y atTop (Icc (0:ℝ) 2) ∧ MainMotion γ b r Y ∧
      Y 0 = 3 ∧ MainMotion γ b r (fun t => Y t-3) ∧
      TendstoUniformlyOn (fun n t => F (σ n) t-3) (fun t => Y t-3) atTop (Icc (0:ℝ) 2) := by
  obtain ⟨σ,Y,hσ,hu,hy⟩ := compact hf (fun n => (h₀ n).trans (hh n))
  have ht := hu.tendsto_at (show (0:ℝ) ∈ Icc (0:ℝ) 2 by norm_num)
  have hs : Tendsto (fun n => |F (σ n) 0 - 3|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun n => h₀ (σ n)) (hη.comp hσ.tendsto_atTop)
  have heq : Y 0 = 3 := sub_eq_zero.mp (abs_eq_zero.mp
    (tendsto_nhds_unique ((ht.sub_const 3).abs) hs))
  refine ⟨σ,Y,hσ,hu,hy,heq,hy.shift 3,?_⟩
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn t ht
  simpa only [Function.comp_apply,Real.dist_eq,sub_sub_sub_cancel_right] using hn t ht

end MainMotion
end Glass.Walk12.Chain


