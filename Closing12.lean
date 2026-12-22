import PhysicalSlice12
import Seeing12
import Launch12

/-! §5. Closing before the first contact. All right-going labels
launched at the remote return fan are to the left of the observed
trailer. Thus the speed estimate at its right trace does not require
a bootstrap on the distance to the main shock. -/

noncomputable section
open Finset Real MeasureTheory Filter
open scoped Topology NNReal
namespace Glass.Walk12.Chain
open New12 Initial12 Evolution12 Interaction12 Refine12 StartRow12

variable {γ δ ε D C X b r t : ℝ} {K : Set Point} {a : SlabData}
  {B m n : ℕ} {x : Chain} {M Z : ℝ → ℝ}

namespace Base
variable (h : x.Base γ δ ε C X K B)

/-- Bound all the mass between a trailer and the main shock,
excluding both endpoints. -/
theorem between_mass (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (j : Fin (x.b 0).m) (k : ℕ) (hk : k ≤ x.n)
    (l : Fin (x.b k).m) (hl : h.labels.loc k (h.key j) = l.val)
    (ht : t ∈ Set.Icc (x.t k) (x.t (k+1)))
    (u : Fin (x.b k).m) (hu : 1/2 + 5/4*t < slabPos (x.b k) t u) :
    (∑ i : Fin (x.b k).m with u.val < i.val ∧ i.val < l.val, size ((x.b k).f i)) ≤
      rearCost C (x.b 0) j.val := by
  let P (i : ℕ) := u.val < i ∧ i < l.val
  let Q (i : ℕ) := i ≠ j.val ∧ (fam (x.b 0) i ≠ 2 ∨ 1/2 < pos (x.b 0) 0 i)
  classical
  have lift (i) (hi : h.labels.birth i = 0) (hp : 0 < h.labels.weight i k)
      (hx : P (h.labels.loc k i)) : Q (h.labels.start i) := by
    obtain ⟨w,rfl⟩ := h.from_zero i hi
    rw [(h.key_data w).2]
    refine ⟨fun he => hx.2.ne (by rw [show w = j from Fin.ext he,hl]),?_⟩
    by_contra! he
    have hw : h.labels.kind (h.key w) = 2 := by
      unfold Transfers.kind
      rw [hi,(h.key_data w).2]
      exact he.1
    have hback := (h.cone _ hi hw k hk hp ht.1).2
    have hz : h.path (h.key w) 0 0 ≤ 1/2 := by
      rw [(h.launch w).2.2]
      simpa [pos] using he.2
    have hv : h.labels.loc k (h.key w) < (x.b k).m := hx.2.trans l.isLt
    obtain ⟨h₁,h₂⟩ := (h.rows k hk).faces
    have hpos : slabPos (x.b k) t u ≤ h.path (h.key w) k t := by
      simp [path,FrontHistory.position,G,hv]
      exact between_faces h₁ h₂ t ht (show u ≤ ⟨_,hv⟩ from hx.1.le)
    linarith only [hu,hz,hpos,hback]
  simpa [P,Q,other,fam,pos,rearCost,smallCost] using h.outside sel hc hs k hk P Q lift

end Base

/-- The velocity of the trailing shock is strictly above the sound
speed to its right. Its entropy correction is included in the bound. -/
theorem rear_velocity (H : Box γ D ε K) (h : RowOK γ δ K a)
    (hs : Gap12.Sharp γ a)
    (u l : Fin a.m) (hu : orientation (a.f u) = -1) (hl : orientation (a.f l) = -1)
    (hul : u < l) (hsize : |size (a.f l)-b| ≤ 2*r)
    (ha : ‖a.p (l.val+1)-base γ‖ ≤ r)
    (hm : (∑ i : Fin a.m with u.val < i.val ∧ i.val < l.val, size (a.f i)) ≤ r)
    (hb : b ∈ Set.Icc (0:ℝ) (1/8)) (hr : r ≤ 1/16)
    (hcub : 2*shockCoeff γ*(b+2*r)^3 ≤ 2*r) (hsm : (D+4)*r ≤ 1/16) :
    chi γ (2*b) - (4*((D+4)*r)+b^2) ≤ a.s u := by
  have hD := H.lip.1
  have he : ‖a.p (u.val+1)-a.p l.val‖ ≤ (D+1)*r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ D+1))
    exact strip_norm H h l _ hul _ fun i hi hi' => ⟨hi,hi'⟩
  have hz : size (a.f l) ≤ b+2*r := by linarith only [(abs_le.mp hsize).2]
  have hg := H.gas
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sizes _).1 hz 3) (mul_nonneg zero_le_two (shockCoeff_pos hg).le)
  obtain ⟨hq,hS⟩ := rear_bounds hg h l hl hsize
    (by linarith only [hz,hb.2,hr]) ha _ he
  have hq' : |(a.p (u.val+1)).1 - b| ≤ (D+4)*r := hq.trans_eq (by ring)
  have hS' : |(a.p (u.val+1)).2.2 - entropy γ (reference γ)| ≤ (D+4)*r :=
    hS.trans (by linarith only [h₁,hcub])
  have hc := (abs_le.mp (rear_speed_error hg hb hsm hq' hS')).1
  have ht : shock (a.f u) = some true := by
    unfold orientation at hu
    split_ifs at hu <;> first | assumption | norm_num at hu
  have hv := (hs u true ht).1
  simp only [Gap12.sign,ite_true,one_mul,sound] at hv
  exact (show chi γ (2*b) - (4*((D+4)*r)+b^2) ≤
    acousticC γ (a.p (u.val+1)).1 (a.p (u.val+1)).2.2 by linarith only [hc]).trans
      ((le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (by norm_num))).trans hv.le)

structure ClosingBand (γ D b r : ℝ) : Prop where
  size : b ∈ Set.Icc (0:ℝ) (1/8)
  radius : r ≤ 1/16
  cubic : 2*shockCoeff γ*(b+2*r)^3 ≤ 2*r
  small : (D+4)*r ≤ 1/16
  gap : b/16 ≤ chi γ (2*b) - (4*((D+4)*r)+b^2) - (chi γ b+7*r)

theorem closing_band (hg : 1 < γ) (hD : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {b r : ℝ}, 0 < b → b ≤ ε →
      b^2 ≤ r → 4*((D+4)*r)+b^2 ≤ b/32 → ClosingBand γ D b r := by
  obtain ⟨ε,hε,hband⟩ := marker_bands hg
  refine ⟨min ε (1/8),by positivity,?_⟩
  intro b r hb hb' hl hu
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb'
  have h₃ := (hband b hb h₁).2.2.2.2.1
  have hr := (sq_nonneg b).trans hl
  have h₄ := mul_nonneg hD.le hr
  have hs : 7*r ≤ b/32 := by linarith only [hu,h₄,hr,sq_nonneg b]
  refine ⟨⟨hb.le,h₂⟩,by linarith only [hs,h₂],?_,
    by linarith only [hu,h₂,sq_nonneg b],by linarith only [hu,h₃,hs]⟩
  have hc : shockCoeff γ ≤ 1 := by
    unfold shockCoeff
    nlinarith [(alpha_bounds hg).1,(alpha_bounds hg).2]
  have hm := pow_le_pow_left₀ (show 0 ≤ b+2*r by positivity) (show b+2*r ≤ 2*b by
    linarith only [hs,hb]) 3
  have hz := mul_le_mul_of_nonneg_right h₂ (sq_nonneg b)
  linarith only [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (b+2*r)^3 by positivity),hm,hz,hl]

namespace Complete
open scoped Classical
variable (p : x.Complete γ δ ε C X K B m a)

theorem trailer_closing (H : Box γ D ε K)
    {j : Fin (x.b 0).m} (hM : p.MainPath j b r M)
    (hcost : rearCost C (x.b 0) j.val ≤ r) (hc : ClosingBand γ D b r)
    (hn : n ≤ x.n) (hcut : ∀ k ≤ x.n, x.t k ≤ 2 → k ≤ n)
    (i : ↥(p.walk.survivors n)) (hZ : p.walk.OnRow (p.walk.key i.val) Z) :
    ∀ t ∈ Set.Icc (0:ℝ) 2, (∀ r ∈ Set.Ico 0 t, Z r < M r) →
      ∀ s ∈ Set.Icc 0 t, (b/16)*(t-s) ≤ (M s-Z s) - (M t-Z t) := by
  apply p.close_from_rows hM i hZ
  intro k hk ht ht' hstrict
  have hn' (v) (hv : v ≤ x.n) : 0 ≤ x.t v := by
    induction v with
    | zero => exact p.walk.start.ge
    | succ v ih =>
      exact (ih (by omega)).trans (p.walk.rows v (by omega)).time
  have ha : x.t k ∈ Set.Icc (0:ℝ) 2 := ⟨hn' k hk,ht'.le⟩
  have ht₀ : x.t k ∈ Set.Icc (x.t k) (x.t (k+1)) := ⟨le_rfl,ht.le⟩
  let s : Obs x n := ⟨k,x.t k,hcut k hk ht'.le,ht₀,ht'.le⟩
  obtain ⟨l,hl,ho,hw,hr,hv,hpos⟩ := hM.rows k hk ht'.le
  obtain ⟨u,hu,hd,_⟩ := p.walk.front _ k hk
    ((p.walk.key_data _).1.trans_le (Nat.zero_le _)) (p.walk.survivor_live n i s)
  have hd' := hd.symm.trans ((p.walk.launch i.val).2.1.trans (p.walk.survivor_data n i).1.1)
  have h₁ : p.walk.shockAt n s i = slabPos (x.b k) (x.t k) u := by
    simp [Base.shockAt,s,Base.path,hu,FrontHistory.position,G]
  have h₂ : Z (x.t k) = slabPos (x.b k) (x.t k) u := (hZ _ hk _ ha ht₀).trans h₁
  have h₃ := p.walk.shock_strip hn s i
  rw [h₁] at h₃
  change 1/2+5/4*x.t k < _ at h₃
  have h₄ : 1/2+5/4*x.t k < slabPos (x.b k) (x.t k) u := by linarith only [h₃]
  rw [h₂,hpos _ ha ht₀] at hstrict
  have hrow := p.walk.rows k hk
  have hul : u < l := lt_of_not_ge fun h => hstrict.not_ge (hrow.faces.1 h)
  have hs : 8*C*mass (x.b 0) ≤ 1 := by
    rw [← p.walk.initial,p.stock]; exact p.small
  have hm := (p.walk.between_mass p.selected p.coeff.le hs j k hk l hl ht₀ u h₄).trans hcost
  have hvel := rear_velocity H hrow.legal ((p.guards k hk).2 ht) u l hd' ho hul hw hr hm
    hc.size hc.radius hc.cubic hc.small
  have hspeed := (abs_le.mp hv).2
  simp only [Base.velocity,hu,hl,FrontHistory.velocity,G]
  simp
  linarith only [hvel,hspeed,hc.gap]

end Complete
end Glass.Walk12.Chain

namespace Glass.Launch12
open Set Average12
variable {ν H b B : ℝ} {C : ℝ → ℝ → ℝ} {Y : ℝ → ℝ} {n : ℕ}

theorem marker_lip (hν : 0 < ν) (hB : ∀ t ∈ Icc (0:ℝ) H, ∀ᵐ y, |C t y| ≤ B)
    (h : MarkerFlow H (fun t => mean ν (C t)) Y) :
    LipschitzOnWith B.toNNReal (fun t => Y t+3) (Icc 0 H) := by
  have aux (s t) (hs : s ∈ Icc (0:ℝ) H) (ht : t ∈ Icc (0:ℝ) H) (hst : s ≤ t) :
      dist (Y t+3) (Y s+3) ≤ (↑B.toNNReal:ℝ) * dist t s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal B) dist_nonneg)
    rw [Real.dist_eq,add_sub_add_right_eq_sub,Real.dist_eq,(h _ hs _ ht hst).2,← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards with r hr
    rw [Set.uIoc_of_le hst] at hr
    rw [Real.norm_eq_abs]
    exact mean_bound hν (hB r ⟨hs.1.trans hr.1.le,hr.2.trans ht.2⟩) _
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
  rcases le_total s t with h|h
  · exact aux _ _ hs ht h
  rw [dist_comm,dist_comm t s]
  exact aux _ _ ht hs h

/-- With both approximation errors bounded by ν, all cell margins
hold uniformly in the number of trailers. -/
theorem mesh_margin (n : ℕ) (hb : 0 < b) (hb' : b ≤ 1/1024)
    (ht : H ∈ Icc (0:ℝ) (4/3)) :
    let ν := width n b
    ν ≤ 1/4 ∧ 2*((2*ν + 2*(∫ _t in Icc 0 H, ν) + ν)/(b/16)) + ν <
      1/(4*((n:ℝ)+1)) := by
  intro ν
  have hν : 0 < ν := by unfold ν width; positivity
  have h₁ : ν*((n:ℝ)+1) = b^2 := div_mul_cancel₀ _ (by positivity)
  have h₂ : b^2 ≤ b := by nlinarith
  constructor
  · linarith only [h₁,h₂,hb',mul_nonneg hν.le (Nat.cast_nonneg (α := ℝ) n)]
  have he : (∫ _t in Icc 0 H, ν) = H*ν := by
    rw [setIntegral_const,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal ht.1,
      smul_eq_mul]
  rw [he]
  calc
    _ ≤ 2*((2*ν + 2*(4/3*ν) + ν)/(b/16)) + ν := by gcongr; exact ht.2
    _ = (544/3*b + b^2)/((n:ℝ)+1) := by unfold ν width; field_simp; ring
    _ < 1/(4*((n:ℝ)+1)) := by
      rw [show 1/(4*((n:ℝ)+1)) = (1/4)/((n:ℝ)+1) by field_simp,
        div_lt_div_iff_of_pos_right (by positivity)]
      linarith only [hb',h₂]

end Glass.Launch12

namespace Glass.TrainMesh12.Passage
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Set Launch12
open scoped Classical

variable {γ δ ε D C L V η r c b H : ℝ} {K : Set Point} {n m k : ℕ}
  {d : TrainData n c b} {U : Path} {M F : ℝ → ℝ}
  (a : Passage d K γ δ ε C L V η r m U M)
  {x s : Fin n → ℝ} {Y : Fin n → ℝ → ℝ} {G : ℝ → ℝ → ℝ}

/-- The meeting of an actual retained trailer records the same
initial key as in the retained-mass estimate. -/
def Absorbed (A : a.p.walk.Marks k) (i : Fin n) (x : ℝ) : Prop :=
  ∃ (j : ↥(a.p.walk.survivors k)) (Z : ℝ → ℝ) (u : ℝ),
    j.val = a.q.index i ∧ j ∉ A.bad ∧ a.q.retained A i = a.p.walk.leftOver k j ∧
    a.p.walk.OnRow (a.p.walk.key j.val) Z ∧ u ∈ Set.Ico (0:ℝ) 2 ∧
    Z u = M u ∧ (∀ t ∈ Set.Ico 0 u, Z t < M t) ∧
    |M u - 3 - x| < 1/(4*((n:ℝ)+1))

theorem absorption (Hbox : Box γ D ε K)
    (hm : (D+1)*(2*mass a.a) ≤ D*ε) (hs : 2*mass a.a ≤ 1/2)
    (hcost : rearCost C (a.x.b 0) a.q.main.val ≤ r) (hc : ClosingBand γ D b r)
    (hb : 0 < b) (hb' : b ≤ 1/1024)
    (hη : η ≤ width n b)
    (hk : k ≤ a.x.n) (hcut : ∀ l ≤ a.x.n, a.x.t l ≤ 2 → l ≤ k)
    (A : a.p.walk.Marks k) (i : Fin n) (hi : 0 < a.q.retained A i)
    (hmark : Markers b x F G s Y) (hoff : d.z i = -Y i 0)
    (hbound : ∀ t ∈ Set.Icc (0:ℝ) (4/3), ∀ᵐ y, |G t y| ≤ H)
    (hF : MainMotion γ b r F) (hF₀ : F 0 = 0)
    (hκ : ∀ t ∈ Set.Icc (0:ℝ) 2, |M t-3 - F t| ≤ width n b)
    (ha : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (s i)), ∀ l ≤ a.x.n,
      t ∈ Set.Ioo (a.x.t l) (a.x.t (l+1)) →
      |deriv (fun u => Y i u+3) t -
        (∫ y in (Y i t+3-width n b)..(Y i t+3), rowSound γ (a.x.b l) t y)/width n b| ≤ width n b)
    (hv : ∀ (Z : ℝ → ℝ) (T : ℝ), T ≤ 2 → Marker12.Speed T (3/4) (5/4) Z →
      ContinuousOn Z (Set.Icc 0 T) → ContinuousOn (fun t => Y i t+3) (Set.Icc 0 T) →
      a.x.Visits D (width n b) T Z (fun t => Y i t+3)) :
    a.Absorbed A i (x i) := by
  let ν := width n b
  have hν : 0 < ν := by unfold ν width; positivity
  obtain ⟨ht,hx,hflow,hy,_,hclose⟩ := hmark.2.2.2 i
  have ht' := Set.Ioo_subset_Icc_self ht
  obtain ⟨hν',hmargin⟩ := mesh_margin n hb hb' ht'
  have hη' : η ≤ 1/2 := by linarith only [hη,hν']
  obtain ⟨hw,j,hj,hgood,hleft⟩ := a.q.unmarked A hη' i hi
  have hj' : j.val = a.q.trailer i hw := by simpa [Layout.index,hw] using hj
  obtain ⟨hord,_,_,_,hinit⟩ := a.q.behind i hw
  obtain ⟨Z,hZ,hz⟩ := a.p.trailer hcut j
  have h0 : |Y i 0+3-Z 0| ≤ ν := by
    rw [hz,hj',abs_sub_comm]
    rw [hoff,sub_neg_eq_add,add_comm (3:ℝ)] at hinit
    exact hinit.trans hη
  have hY := marker_lip hν hbound hflow
  have hle := a.p.before_main a.motion a.q.front_label hk hcut j (hj'.le.trans hord.le) hZ
  have hspeed := a.p.trailer_speed hcut j hZ
  have hZ' := a.p.trailer_closing Hbox a.motion hcost hc hk hcut j hZ
  have hcont := (a.p.trailer_lip hcut j hZ).continuousOn
  have hv' (u) (hu : u ∈ Set.Icc 0 (s i)) (_ : ∀ r ∈ Set.Ico 0 u, Z r < M r) :
      a.x.Visits D ν u Z (fun t => Y i t+3) := by
    have hu' : u ≤ 2 := by linarith only [hu.2,ht.2]
    have hsub : Set.Icc 0 u ⊆ Set.Icc (0:ℝ) 2 := Set.Icc_subset_Icc_right hu'
    exact hv Z u hu' (fun s hs t ht => hspeed s (hsub hs) t (hsub ht))
      (hcont.mono hsub) (hY.continuousOn.mono (Set.Icc_subset_Icc_right (hu.2.trans ht.2.le)))
  have hmain : Marker12.Speed 2 (3/4) (5/4) (fun t => F t+3) := by
    simpa [sub_neg_eq_add] using (hF.shift (-3)).coarse
  have hdiff (t) (h : t ∈ Set.Icc 0 (s i)) : |M t-(F t+3)| ≤ ν := by
    rw [show M t-(F t+3) = M t-3-F t by ring]
    exact hκ t ⟨h.1,by linarith only [h.2,ht.2]⟩
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hN : 2 ≤ (n:ℝ)+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
  have hgap (t) (h : t ∈ Set.Icc 0 (s i)) :
      (b/16)*(s i-t) ≤ F t+3-(Y i t+3) ∧ F t+3-(Y i t+3) ≤ 1/4 := by
    rw [add_sub_add_right_eq_sub]
    exact ⟨(hclose t h).1,(hclose t h).2.2.le⟩
  obtain ⟨u,hu,he,hpre,_,_,hloc⟩ := a.p.marked_absorption (d := b/16) (e := fun _ => ν) Hbox
    hm hs hk hcut A j hgood hZ ht' (hY.mono (Set.Icc_subset_Icc_right ht.2.le)) hν hν'
    h0 (integrableOn_const (μ := volume) (s := Set.Icc 0 (s i)) (by simp)) (fun _ _ => hν.le) ha hv' a.motion.motion hmain
    (by simp [hF₀]; norm_num) hdiff hle (by simp only [hy,hx]) (by positivity) hN
    hZ' hgap hmargin
  refine ⟨j,Z,u,hj,hgood,hleft,hZ,hu,he,hpre,?_⟩
  rw [show M u-3-x i = Z u-(Y i (s i)+3) by rw [he,hy]; ring]
  exact hloc

end Glass.TrainMesh12.Passage

