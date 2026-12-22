import Relay12
import Paper.Sections.Restrict
import Paper.Sections.Join
import Paper.Sections.Entropy
import Paper.Sections.Transport

/-! Return all 2j trains to the original spatial frame. The open-strip
equations and every convex entropy inequality pass through the cut and
the reflection. The fifth passage is kept through time 8 so its slanted
trace is an actual restriction of the concatenated solution. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Glass.Stitch12
open New12 New12.Trains Relay12

variable {γ L T S b c Z ρ σ : ℝ} {U V : Path} {f g : Profile} {φ : Test}
  {E Q : State → ℝ} {n j : ℕ}

private theorem whole (h : IsTest L T φ) (U : Path) (E Q : State → ℝ) :
    weak L T U E Q φ = ∫ z, weakFn U E Q φ z := by
  change (∫ z in strip L T, weakFn U E Q φ z) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [weakFn,fderiv_of_notMem_tsupport ℝ (mt (@h.2.2 z) hz)]
  simp

def cut (U : Path) : Path := fun t x => U t (x+3)
def lift (φ : Test) : Test := fun z => φ (z + (0,-3))

theorem lift_test (h : IsTest 1 6 φ) : IsTest 4 8 (lift φ) := by
  refine ⟨h.1.comp (contDiff_id.add contDiff_const),
    h.2.1.comp_homeomorph (Homeomorph.addRight ((0,-3) : ℝ × ℝ)),?_⟩
  intro z hz
  have he := tsupport_comp_subset_preimage φ
    (show Continuous (fun x : ℝ × ℝ => x + (0,-3)) by fun_prop) hz
  have hh := h.2.2 he
  simp only [strip,mem_prod,mem_Ioo,Prod.fst_add,Prod.snd_add] at hh ⊢
  rcases hh with ⟨⟨_,_⟩,_,_⟩
  repeat' first | constructor | linarith

private theorem lift_weak (h : IsTest 1 6 φ) :
    weak 1 6 (cut U) E Q φ = weak 4 8 U E Q (lift φ) := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have he : MeasurableEmbedding (fun z : ℝ × ℝ => z + (0,-3)) :=
    (Homeomorph.addRight ((0,-3) : ℝ × ℝ)).isClosedEmbedding.measurableEmbedding
  rw [whole h,whole (lift_test h)]
  conv_lhs => rw [← (measurePreserving_add_right volume ((0,-3) : ℝ × ℝ)).integral_comp he]
  have hd (z : ℝ × ℝ) : fderiv ℝ (lift φ) z = fderiv ℝ φ (z + (0,-3)) := by
    unfold lift
    rw [fderiv_comp_add_right]
  simp only [weakFn,hd,cut,Prod.fst_add,Prod.snd_add,add_zero,neg_add_cancel_right]

theorem cut_admissible (hu : Admissible γ 4 8 U) : Admissible γ 1 6 (cut U) := by
  obtain ⟨K,hK,hp,hv⟩ := hu.2.1
  refine ⟨?_,⟨K,hK,hp,?_⟩,?_,?_⟩
  · let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hm : MapsTo (fun z : ℝ × ℝ => z+(0,3)) (strip 1 6) (strip 4 8) := by
      rintro z ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      change (0 < z.1+0 ∧ z.1+0 < 8) ∧ 0 < z.2+3 ∧ z.2+3 < 4
      repeat' first | constructor | linarith
    have ha := hu.1.comp_quasiMeasurePreserving
      ((measurePreserving_add_right volume ((0,3) : ℝ × ℝ)).quasiMeasurePreserving.restrict hm)
    simpa only [Function.comp_def,Prod.fst_add,Prod.snd_add,add_zero,cut] using ha
  · intro t ht
    exact New12.right_window_ae (P := fun x => U t x ∈ K)
      (hv t ⟨ht.1,ht.2.trans (by norm_num)⟩)
  · intro i φ h
    rw [lift_weak h]
    exact hu.2.2.1 i _ (lift_test h)
  intro E Q hq φ h hn
  rw [lift_weak h]
  exact hu.2.2.2 E Q hq _ (lift_test h) (fun _ => hn _)

theorem cut_l1 (hf : Integrable f (dx 4)) (hg : Integrable g (dx 4)) :
    l1 1 (fun x => f (x+3)) (fun x => g (x+3)) ≤ l1 4 f g := by
  let P := fun x => ‖f x - g x‖
  have he : MeasurableEmbedding (fun x : ℝ => x+3) :=
    (Homeomorph.addRight (3:ℝ)).isClosedEmbedding.measurableEmbedding
  have hm := measurePreserving_add_right volume (3:ℝ)
  have hp : MapsTo (fun x : ℝ => x+3) (Ioo 0 1) (Ioo 0 4) := by
    rintro x ⟨_,_⟩
    constructor <;> linarith
  have hle : (dx 1).map (fun x => x+3) ≤ dx 4 := by
    refine (Measure.map_mono (volume.restrict_mono_set hp.subset_preimage)
      hm.measurable).trans_eq ?_
    rw [← Measure.restrict_map hm.measurable measurableSet_Ioo, hm.map_eq]
    rfl
  change (∫ x, P (x+3) ∂dx 1) ≤ ∫ x, P x ∂dx 4
  rw [← he.integral_map]
  exact integral_mono_measure hle (ae_of_all _ fun _ => norm_nonneg _) (hf.sub hg).norm

theorem cut_time (h : TimeLip 4 8 U) : TimeLip 1 6 (cut U) := by
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 6) : t ∈ Icc (0:ℝ) 8 :=
    ⟨ht.1,ht.2.trans (by norm_num)⟩
  obtain ⟨K,hK,hk⟩ := h.2
  refine ⟨fun t ht => ?_,K,hK,fun s hs t ht =>
    (cut_l1 (h.1 _ (hi t ht)) (h.1 _ (hi s hs))).trans (hk s (hi s hs) t (hi t ht))⟩
  change Integrable (fun x => U t (x+3)) (dx 1)
  simpa only [show (4:ℝ)-3 = 1 by norm_num] using
    shifted_slice_integrable (by norm_num : (0:ℝ) ≤ 3) (h.1 t (hi _ ht))

def reflect (U : Path) : Path := fun t => reverse (U t)

def R : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    { toFun := turn
      map_add' := by
        intro u v
        ext i
        fin_cases i
        · rfl
        · exact neg_add _ _
        · rfl
      map_smul' := by
        intro c u
        ext i
        fin_cases i
        · rfl
        · exact (mul_neg c (u 1)).symm
        · rfl }

theorem physical {u : State} (hu : Physical γ u) : Physical γ (R u) := by
  exact ⟨hu.1,by rw [show R u = turn u from rfl,turn_pressure]; exact hu.2⟩

theorem flux_R (u : State) : flux γ (R u) = -R (flux γ u) := by
  change flux γ (turn u) = -turn (flux γ u)
  rw [flux,turn_pressure]
  ext i
  fin_cases i
  · rfl
  · exact (neg_neg (pressure γ u)).symm
  · exact mul_neg _ _

theorem pair (hg : 1 < γ) (h : EntropyPair γ E Q) :
    EntropyPair γ (E ∘ R) (-(Q ∘ R)) := by
  obtain ⟨he,hq,hc,hd⟩ := h
  have hm : MapsTo R {u | Physical γ u} {u | Physical γ u} := fun u hu => physical hu
  refine ⟨he.comp R.contDiff.contDiffOn hm,(hq.comp R.contDiff.contDiffOn hm).neg,
    ⟨physical_convex hg,?_⟩,?_⟩
  · intro u hu v hv a b ha hb hab
    simp only [Function.comp_apply,map_add,map_smul]
    exact hc.2 (hm hu) (hm hv) ha hb hab
  intro u hu
  have hv := hm hu
  have hV := (physical_open hg).mem_nhds hv
  have h₁ := (he.contDiffAt hV).differentiableAt (by simp)
  have h₂ := (hq.contDiffAt hV).differentiableAt (by simp)
  have hh := ((flux_diff hv).hasFDerivAt.comp u (R.hasFDerivAt (x := u))).neg
  have eq : -(flux γ ∘ R) = R ∘ flux γ := funext fun x => by
    simp only [Pi.neg_apply,Function.comp_apply,flux_R,neg_neg]
  rw [eq] at hh
  have hr := hh.unique (R.hasFDerivAt.comp u (flux_diff hu).hasFDerivAt)
  rw [((h₂.hasFDerivAt.comp u R.hasFDerivAt).neg).fderiv,
    (h₁.hasFDerivAt.comp u R.hasFDerivAt).fderiv,hd _ hv]
  ext w
  have hw := DFunLike.congr_fun hr w
  simp only [neg_apply,ContinuousLinearMap.comp_apply] at hw ⊢
  rw [← hw,map_neg]

def flip (z : ℝ × ℝ) := (z.1,1-z.2)

def flipHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := flip
  invFun := flip
  left_inv z := by simp [flip]
  right_inv z := by simp [flip]
  continuous_toFun := continuous_fst.prodMk (continuous_const.sub continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_const.sub continuous_snd)

theorem flip_test (h : IsTest 1 T φ) : IsTest 1 T (φ ∘ flip) := by
  have hc : ContDiff ℝ ∞ flip := contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  refine ⟨h.1.comp hc,h.2.1.comp_homeomorph flipHomeo,?_⟩
  intro z hz
  obtain ⟨ht,hx,hy⟩ := h.2.2 (tsupport_comp_subset_preimage φ hc.continuous hz)
  change 0 < 1-z.2 at hx
  change 1-z.2 < 1 at hy
  exact ⟨ht,by linarith,by linarith⟩

theorem flip_weak (h : IsTest 1 T φ) :
    weak 1 T (reflect U) E Q φ = weak 1 T U (E ∘ R) (-(Q ∘ R)) (φ ∘ flip) := by
  have hm : MeasurePreserving flip volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (volume.measurePreserving_sub_left (1:ℝ))
  have hd (z v : ℝ × ℝ) :
      fderiv ℝ (φ ∘ flip) z v = fderiv ℝ φ (flip z) (v.1,-v.2) := by
    have hh : HasFDerivAt flip ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (-ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub 1)
    rw [((h.1.differentiable (by simp) (flip z)).hasFDerivAt.comp z hh).fderiv]
    rfl
  have he : MeasurableEmbedding flip := flipHomeo.isClosedEmbedding.measurableEmbedding
  rw [whole h,whole (flip_test h)]
  conv_lhs => rw [← hm.integral_comp he]
  apply integral_congr_ae
  filter_upwards with z
  simp only [weakFn,hd,Pi.neg_apply,Function.comp_apply,reflect,reverse,flip,sub_sub_cancel,
    neg_zero,show ((0,-1) : ℝ × ℝ) = -(0,1) by simp, map_neg,neg_mul_neg]
  rfl

private theorem keep : MeasurePreserving (fun x : ℝ => 1-x) (dx 1) (dx 1) := by
  have h := (volume.measurePreserving_sub_left (1:ℝ)).restrict_preimage
    (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)
  have he : (fun x : ℝ => 1-x) ⁻¹' Ioo (0:ℝ) 1 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [he] at h
  exact h

theorem flip_eq (h : SliceEq 1 f g) : SliceEq 1 (reverse f) (reverse g) :=
  (keep.quasiMeasurePreserving.ae h).mono fun _ he => congrArg turn he

theorem reflect_admissible (hg : 1 < γ) (hu : Admissible γ 1 T U) :
    Admissible γ 1 T (reflect U) := by
  obtain ⟨K,hK,hp,hv⟩ := hu.2.1
  refine ⟨?_,⟨R '' K,hK.image R.continuous,?_,?_⟩,?_,?_⟩
  · have hm : MeasurePreserving flip volume volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod (volume.measurePreserving_sub_left (1:ℝ))
    have hs : MapsTo flip (strip 1 T) (strip 1 T) := by
      rintro z ⟨ht,hx,hy⟩
      exact ⟨ht,show 0 < 1-z.2 by linarith,show 1-z.2 < 1 by linarith⟩
    exact R.continuous.comp_aestronglyMeasurable
      (hu.1.comp_quasiMeasurePreserving (hm.quasiMeasurePreserving.restrict hs))
  · rintro _ ⟨u,hu,rfl⟩
    exact physical (hp hu)
  · intro t ht
    filter_upwards [keep.quasiMeasurePreserving.ae (hv t ht)] with x hx
    exact ⟨_,hx,rfl⟩
  · intro i φ h
    rw [flip_weak h]
    have he := hu.2.2.1 i _ (flip_test h)
    have hq : -(fun u => flux γ (R u) i) = fun u => R (flux γ u) i := by
      funext u
      rw [Pi.neg_apply,flux_R,PiLp.neg_apply,neg_neg]
    change weak 1 T U (fun u => R u i) (-(fun u => flux γ (R u) i)) (φ ∘ flip) = 0
    rw [hq]
    fin_cases i
    · exact he
    · change weak 1 T U (fun u => -(u 1)) (fun u => -(flux γ u 1)) (φ ∘ flip) = 0
      unfold weak
      simp only [neg_mul,← neg_add,integral_neg]
      exact neg_eq_zero.mpr he
    exact he
  intro E Q he φ h hn
  rw [flip_weak h]
  exact hu.2.2.2 _ _ (pair hg he) _ (flip_test h) (fun _ => hn _)

theorem flip_l1 (f g : Profile) : l1 1 (reverse f) (reverse g) = l1 1 f g := by
  have he : MeasurableEmbedding (fun x : ℝ => 1-x) :=
    (Homeomorph.subLeft (1:ℝ)).isClosedEmbedding.measurableEmbedding
  unfold l1
  conv_rhs => rw [← keep.integral_comp he]
  apply integral_congr_ae
  filter_upwards with x
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  generalize hf : f (1-x) = u
  generalize hg : g (1-x) = v
  simp only [reverse,hf,hg]
  change (u 0-v 0)^2+((-u 1- -v 1)^2+((u 2-v 2)^2+0)) =
    (u 0-v 0)^2+((u 1-v 1)^2+((u 2-v 2)^2+0))
  ring

structure Piece (γ T ρ : ℝ) (f g : Profile) (U : Path) : Prop where
  positive : 0 < T
  admissible : Admissible γ 1 T U
  time : TimeLip 1 T U
  near : ∀ t ∈ Icc 0 T, Near 1 (reference γ) ρ (U t)
  start : SliceEq 1 (U 0) f
  finish : SliceEq 1 (U T) g

namespace Piece

theorem budget (h : Piece γ T ρ f g U) : Budget 1 T (reference γ) ρ U := by
  obtain ⟨K,_,hk⟩ := h.time.2
  exact ⟨lip_continuous h.time.1 (C := K) hk,h.near⟩

theorem widen (h : Piece γ T ρ f g U) (hle : ρ ≤ σ) : Piece γ T σ f g U :=
  ⟨h.positive,h.admissible,h.time,fun t ht => ⟨(h.near t ht).1,
    (h.near t ht).2.trans (ENNReal.ofReal_le_ofReal hle)⟩,h.start,h.finish⟩

theorem from_train {h : TrainData n c b} (l : Relay12.Leg γ Z h f g U) :
    Piece γ 6 (Z*b) f g (cut U) :=
  ⟨by norm_num,cut_admissible l.admissible,cut_time l.time,l.bounds.2.1,l.bounds.1,
    by rw [l.finish]; exact EventuallyEq.rfl⟩

theorem swap (hg : 1 < γ) (hr : 0 < ρ) (h : Piece γ T ρ f g U) :
    Piece γ T ρ (reverse f) (reverse g) (reflect U) := by
  have hp : turn (reference γ) = reference γ := by
    ext i
    fin_cases i
    · rfl
    · exact neg_zero
    · rfl
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : Near 1 (reference γ) ρ (reflect U t) :=
    reverse_near hp hr (h.near t ht)
  obtain ⟨K,hK,hk⟩ := h.time.2
  refine ⟨h.positive,reflect_admissible hg h.admissible,
    ⟨fun t ht => (hn t ht).1,K,hK,?_⟩,hn,flip_eq h.start,flip_eq h.finish⟩
  intro s hs t ht
  rw [reflect,reflect,flip_l1]
  exact hk s hs t ht

theorem append {z : Profile} (h : Piece γ T ρ f g U) (hg : 1 < γ)
    (k : Piece γ S ρ g z V) : Piece γ (T+S) ρ f z (joinPath U V T) := by
  have he : SliceEq 1 (U T) (V 0) := h.finish.trans k.start.symm
  obtain ⟨ha,hb⟩ := concatenate hg h.positive k.positive h.admissible k.admissible
    h.budget k.budget he
  exact ⟨add_pos h.positive k.positive,ha,join_timeLip h.time k.time h.positive k.positive he,
    hb.2,join_initial h.positive h.start,join_terminal k.positive k.finish⟩
end Piece

def Along (U : Path) (a d : ℝ) (V : Path) :=
  ∀ s ∈ Ioc (0:ℝ) d, U (a+s) = V s

private theorem left {a d : ℝ} (h : Along U a d V) (ht : a+d ≤ T) (W : Path) :
    Along (joinPath U W T) a d V := by
  intro s hs
  rw [joinPath,ite_eq_left ((add_le_add_right hs.2 a).trans ht)]
  exact h s hs

private theorem right (U V : Path) (T d : ℝ) : Along (joinPath U V T) T d V := by
  intro s hs
  rw [joinPath,ite_eq_right (not_le.mpr (lt_add_of_pos_right _ hs.1)),add_sub_cancel_left]

variable {K J r : ℝ} {A B : Fin j → TrainData n c b} {F P : ℕ → Profile}
  {M : Fin j → Profile} {Y : ℕ → Path} {X W : Fin j → Path}

/-- Every positive-time slice in each train, including its exit, appears in
the joined path. The joining initial trace is identified in L¹. -/
def Played (X W : Fin j → Path) (k : ℕ) (U : Path) :=
  ∀ i : Fin j, i.val < k → Along U (12*i.val) 6 (cut (X i)) ∧
    Along U (12*i.val+6) 6 (reflect (cut (W i)))

theorem pairs (hg : 1 < γ) (hz : 0 < Z*b)
    (h : Relay12.Run γ K Z r A B F M X W) (k : ℕ) (hk : k ≤ j) (hp : 0 < k) :
    ∃ U, Piece γ (12*k) (Z*b) (F 0) (F k) U ∧ Played X W k U := by
  have h₁ (i : Fin j) : Piece γ 6 (Z*b) (F i.val) (M i) (cut (X i)) :=
    Piece.from_train (h.plus i)
  have h₂ (i : Fin j) : Piece γ 6 (Z*b) (M i) (F (i.val+1)) (reflect (cut (W i))) := by
    simpa only [twice] using Piece.swap hg hz (Piece.from_train (h.minus i))
  induction k with
  | zero => omega
  | succ k ih =>
    let i : Fin j := ⟨k,hk⟩
    by_cases hk' : k = 0
    · subst k
      refine ⟨joinPath (cut (X i)) (reflect (cut (W i))) 6,?_,?_⟩
      · rw [show (12:ℝ)*((↑(0+1:ℕ)):ℝ) = 6+6 by norm_num]
        exact (h₁ i).append hg (h₂ i)
      intro l hl
      have he : l = i := Fin.ext (by simp only [i]; omega)
      subst l
      simp only [show i.val = 0 from rfl,Nat.cast_zero,mul_zero,zero_add]
      exact ⟨left (U := cut (X i)) (a := 0) (d := 6)
        (fun _ _ => by rw [zero_add]) (by norm_num) _, right _ _ _ _⟩
    obtain ⟨U,hu,hp'⟩ := ih (by omega) (by omega)
    let V := joinPath U (cut (X i)) (12*k)
    refine ⟨joinPath V (reflect (cut (W i))) (12*k+6),?_,?_⟩
    · rw [show (12:ℝ)*(↑(k+1):ℝ) = 12*k+6+6 by push_cast; ring]
      exact (hu.append hg (h₁ i)).append hg (h₂ i)
    intro l hl
    by_cases hli : l.val = k
    · have he : l = i := Fin.ext hli
      subst l
      exact ⟨left (right U _ _ _) le_rfl _,right _ _ _ _⟩
    have hl' : (l.val:ℝ)+1 ≤ k := by exact_mod_cast (show l.val+1 ≤ k by omega)
    obtain ⟨ha,hb⟩ := hp' l (by omega)
    exact ⟨left (left ha (by linarith) _) (by linarith) _,
      left (left hb (by linarith) _) (by linarith) _⟩

theorem pass (h : Restarted γ J c b P Y) (i : ℕ) (hi : i < 4) :
    Piece γ 6 (c*b) (P i) (P (i+1)) (Y i) := by
  have hi' : i < 5 := by omega
  have hsub : Icc (0:ℝ) 6 ⊆ Icc 0 8 := Icc_subset_Icc le_rfl (by norm_num)
  have ht := h.time i hi'
  obtain ⟨L,hL,hl⟩ := ht.2
  refine ⟨by norm_num,admissible_restrict (by norm_num : (6:ℝ) ≤ 8) (h.admissible i hi'),
    ⟨fun t he => ht.1 t (hsub he),L,hL,fun s hs t he => hl s (hsub hs) t (hsub he)⟩,
    fun t he => (h.budget i hi').2 t (hsub he),?_,?_⟩
  · rw [h.start i hi']
    exact EventuallyEq.rfl
  rw [h.end_eq i hi',show slices γ b i (Y i) 6 = Y i 6 by
    funext x; simp [slices,hi.ne]]
  exact EventuallyEq.rfl

theorem before_last (hg : 1 < γ) (hj : 0 < j) (hz : 0 < Z*b)
    (h : Relay12.Run γ K Z r A B F M X W) (he : P 0 = F j)
    (hY : Restarted γ J c b P Y) (k : ℕ) (hk : k ≤ 4) :
    ∃ U, Piece γ (12*j+6*k) (max (Z*b) (c*b)) (F 0) (P k) U ∧ Played X W j U ∧
      ∀ i : ℕ, i < k → Along U (12*j+6*i) 6 (Y i) := by
  induction k with
  | zero =>
    obtain ⟨U,hu,hr⟩ := pairs hg hz h j le_rfl hj
    refine ⟨U,?_,hr,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    rw [he,Nat.cast_zero,mul_zero,add_zero]
    exact hu.widen (le_max_left _ _)
  | succ k ih =>
    obtain ⟨U,hu,hp,hr⟩ := ih (by omega)
    refine ⟨joinPath U (Y k) (12*j+6*k),?_,?_,?_⟩
    · rw [show (12:ℝ)*j+6*(↑(k+1):ℝ) = 12*j+6*k+6 by push_cast; ring]
      exact hu.append hg ((pass hY k hk).widen (le_max_right _ _))
    · intro i hi
      obtain ⟨h₁,h₂⟩ := hp i hi
      have hl : (i.val:ℝ)+1 ≤ j := by exact_mod_cast hi
      have hn : 0 ≤ (k:ℝ) := by positivity
      exact ⟨left h₁ (by linarith) _,left h₂ (by linarith) _⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · have hl' : (i:ℝ)+1 ≤ k := by exact_mod_cast hl
      exact left (hr i hl) (by linarith) _
    exact right _ _ _ _

def lastStart (j : ℕ) : ℝ := 12*j+24

structure Joined (γ b Z c : ℝ) {j : ℕ} (f : Profile) (P : ℕ → Profile)
    (X W : Fin j → Path) (Y : ℕ → Path) (U : Path) : Prop where
  piece : Piece γ (lastStart j+8) (max (Z*b) (c*b)) f (Y 4 8) U
  trains : Played X W j U
  first : ∀ i : ℕ, i < 4 → Along U (12*j+6*i) 6 (Y i)
  last : Along U (lastStart j) 8 (Y 4)
  graph : ∀ x ∈ Ioo (0:ℝ) 1, U (lastStart j+(6+(1-x)/chi γ b)) x = P 5 x

theorem stitch (hg : 1 < γ) (hj : 0 < j) (hz : 0 < Z) (hb : 0 < b)
    (h : Relay12.Run γ K Z r A B F M X W) (he : P 0 = F j)
    (hY : Restarted γ J c b P Y) :
    ∃ U, Joined γ b Z c (F 0) P X W Y U := by
  obtain ⟨V,hu,hv,hp⟩ := before_last hg hj (mul_pos hz hb) h he hY 4 le_rfl
  have hi : (12:ℝ)*j+6*(↑(4:ℕ):ℝ) = lastStart j := by norm_num [lastStart]
  rw [hi] at hu
  have hy : Piece γ 8 (c*b) (P 4) (Y 4 8) (Y 4) :=
    ⟨by norm_num,hY.admissible _ (by decide),hY.time _ (by decide),
      (hY.budget _ (by decide)).2,by rw [hY.start 4 (by decide)]; exact EventuallyEq.rfl,
      EventuallyEq.rfl⟩
  refine ⟨joinPath V (Y 4) (lastStart j),
    hu.append hg (hy.widen (le_max_right _ _)),?_,?_,right _ _ _ _,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := hv i hi
    have hl : (i.val:ℝ)+1 ≤ j := by exact_mod_cast hi
    exact ⟨left h₁ (by unfold lastStart; linarith) _,left h₂ (by unfold lastStart; linarith) _⟩
  · intro i hi
    have hl : (i:ℝ)+1 ≤ 4 := by exact_mod_cast hi
    exact left (hp i hi) (by unfold lastStart; linarith) _
  intro x hx
  have hw := Evolution12.Run.wall_bounds hg hb x
  have hx' : Evolution12.Run.clip x = x := by
    rw [Evolution12.Run.clip,min_eq_left hx.2.le,max_eq_right hx.1.le]
  rw [Evolution12.Run.wall,hx'] at hw
  have hs : 6+(1-x)/chi γ b ∈ Ioc (0:ℝ) 8 :=
    ⟨by linarith [hw.1],by linarith [hw.2]⟩
  rw [right V (Y 4) (lastStart j) 8 _ hs,hY.end_eq 4 (by decide)]
  simp [slices]

/-- The total elapsed time includes the whole last slab. -/
theorem duration (hj : 0 < j) : lastStart j+8 ≤ 44*j := by
  have hi : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold lastStart
  linarith

def Ent (γ ρ : ℝ) (f : Profile) := ∀ᵐ x ∂dx 1, |entropy γ (f x) - entropy γ (reference γ)| ≤ ρ

theorem sal_ent (h : Sal γ ρ f) : Ent γ ρ f := by
  obtain ⟨S,he,hv,_⟩ := h
  filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with x hx hs
  change |sal γ f x - _| ≤ _
  rw [hx]
  exact hv x hs

/-- Monotonicity at fixed material points transfers a two-sided endpoint
bound to every trace, including the horizontal time 6 of the last pass. -/
theorem Piece.all_entropy (hg : 1 < γ) (h : Piece γ T σ f g U)
    (hf : Ent γ ρ f) (hg' : Ent γ ρ g) :
    EntropyBudget γ 1 T (reference γ) ρ U := by
  intro t ht
  have hm {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :=
    entropy_monotone hg h.positive h.admissible h.budget.1 hs ht hst
  filter_upwards [hf,hg',h.start,h.finish,
    hm (left_mem_Icc.mpr h.positive.le) ht ht.1,
    hm ht (right_mem_Icc.mpr h.positive.le) ht.2] with x h₀ h₁ hi he hl hr
  rw [hi] at hl
  rw [he] at hr
  exact abs_le.mpr ⟨(abs_le.mp h₀).1.trans (sub_le_sub hl le_rfl),
    (sub_le_sub hr le_rfl).trans (abs_le.mp h₁).2⟩

theorem Ent.enlarge (h : Ent γ ρ f) (hle : ρ ≤ σ) : Ent γ σ f :=
  h.mono fun _ he => he.trans hle

theorem pass_entropy (hg : 1 < γ) (hJ : 1 ≤ J) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ {c b : ℝ} {P : ℕ → Profile} {Y : ℕ → Path}, 0 < c → c ≤ 1 → 0 < b → c*b ≤ η →
    Restarted γ J c b P Y → ∀ k < 5, ∀ t ∈ Icc (0:ℝ) 8, ∀ {ρ : ℝ}, Ent γ ρ (P k) →
      Ent γ (ρ+D*b^3) (slices γ b k (Y k) t) := by
  obtain ⟨ε,C,hε,hC,H⟩ := New12.interval_passive hg hJ
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr,hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨L,hL⟩ := ((soundPair_smooth γ).mono hD).exists_lipschitzOnWith
    (by decide) (convex_closedBall (reference γ) r) (isCompact_closedBall _ _)
  refine ⟨min ε r,C*((L:ℝ)+1)^3,lt_min hε hr,by positivity,?_⟩
  intro c b P Y hc hc' hb hcb h k hk t ht ρ he
  have hn := h.small k hk
  have hx := near_map (mul_pos hc hb) hn
    (hL.mono (Metric.closedBall_subset_closedBall (le_min_iff.mp hcb).2))
  obtain ⟨ha,ha',_⟩ := exact_initial_size (mul_nonneg L.coe_nonneg (mul_pos hc hb).le) hx
  have hle : amp γ (P k) ≤ ((L:ℝ)+1)*b := by
    exact ha'.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb.le hc') L.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le))
  have hm : C*amp γ (P k)^3 ≤ C*((L:ℝ)+1)^3*b^3 := by
    rw [mul_assoc C,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hle 3) hC.le
  let V := slices γ b k (Y k)
  have hv : V 0 = P k := by
    rw [← h.start k hk]
    funext x
    simp [V,slices]
  have hu := H (by norm_num : (0:ℝ) < 1) (by norm_num) V
  rw [show windowPath 1 V = V by funext s x; simp [windowPath],hv] at hu
  obtain ⟨_,_,_,hi,_⟩ := hu ⟨hn.1,hn.2.trans
    (ENNReal.ofReal_le_ofReal (le_min_iff.mp hcb).1)⟩ (h.track k hk)
  obtain ⟨z,hz,hw⟩ := hi t ht
  filter_upwards [hz,he,ae_restrict_mem measurableSet_Ioo] with x hzx he' hx'
  have hs : ENNReal.ofReal |z x| ≤ ENNReal.ofReal (C*((L:ℝ)+1)^3*b^3) :=
    (le_iSup₂ (f := fun x (_ : x ∈ Ioo (0:ℝ) 1) => ENNReal.ofReal |z x|) x hx').trans
      (((le_add_right le_rfl).trans hw).trans (ENNReal.ofReal_le_ofReal hm))
  have ha' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*((L:ℝ)+1)^3*b^3)).mp hs
  refine (abs_sub_le _ (entropy γ (P k x)) _).trans ?_
  rw [add_comm ρ]
  rw [← hzx] at ha'
  exact add_le_add ha' he'

/-- In addition to the joined path, keep a cubic entropy budget on the
whole horizontal strip and on the physical slanted section. -/
theorem complete (hg : 1 < γ) (hJ : 1 ≤ J) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ {n j : ℕ} {c b K Z r : ℝ} {A B : Fin j → TrainData n c b} {F P : ℕ → Profile}
      {M : Fin j → Profile} {Y : ℕ → Path} {X W : Fin j → Path},
    0 < j → 0 < K → 0 < Z → 0 < c → c ≤ 1 → 0 < b → c*b ≤ η →
    Relay12.Run γ K Z r A B F M X W → P 0 = F j → Restarted γ J c b P Y →
    ∃ U, Joined γ b Z c (F 0) P X W Y U ∧
      EntropyBudget γ 1 (lastStart j+8) (reference γ) ((K+2*Z+5*D)*j*b^3) U ∧
      Ent γ ((K+2*Z+5*D)*j*b^3) (P 5) := by
  obtain ⟨η,D,hη,hD,hpass⟩ := pass_entropy hg hJ
  refine ⟨η,D,hη,hD,?_⟩
  intro n j c b K Z r A B F P M Y X W hj hK hZ hc hc' hb hcb h he hY
  obtain ⟨U,hu⟩ := stitch hg hj hZ hb h he hY
  have hstep := hpass hc hc' hb hcb hY
  let a := Cap K Z c b j (2*j)
  let R := (K+2*Z+5*D)*j*b^3
  have hle : a+5*(D*b^3) ≤ R := by
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    unfold a R Cap
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ K*j*b^3),
      mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ D*b^3)]
  have hp (i : ℕ) (hi : i ≤ 5) : Ent γ (a+i*(D*b^3)) (P i) := by
    induction i with
    | zero =>
      rw [he,Nat.cast_zero,zero_mul,add_zero]
      exact sal_ent (h.full j le_rfl).scalar
    | succ i ih =>
      rw [hY.end_eq i hi,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact hstep i hi 6 (by norm_num) (ih (by omega))
  have hend : Ent γ R (Y 4 8) := by
    have hex := hstep 4 (by decide) 8 (by norm_num) (hp 4 (by decide))
    rw [show slices γ b 4 (Y 4) 8 = Y 4 8 by funext x; simp [slices]] at hex
    exact hex.enlarge (by norm_num; linarith only [hle])
  have hini : Ent γ R (F 0) := by
    refine (sal_ent (h.full 0 (Nat.zero_le _)).scalar).enlarge (le_trans ?_ hle)
    unfold a Cap
    simp only [mul_zero,Nat.cast_zero,zero_mul,add_zero]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  exact ⟨U,hu,hu.piece.all_entropy hg hini hend,
    (hp 5 le_rfl).enlarge (by norm_num; exact hle)⟩

/-- For any prescribed legal positions, a single solution contains all
2j+5 passages. Only the grid modulation conclusion uses Recorded. -/
theorem signed (hg : 1 < γ) :
    ∃ J G K Z s η E H : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < Z ∧ 0 < s ∧ s ≤ 1 ∧
    0 < η ∧ 0 < E ∧ 0 < H ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} {a : Strengths n}
      {x y : Fin j → Fin n → ℝ},
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f →
      ‖a‖ ≤ √c*b → (∀ i, Monotone (x i)) → (∀ i, Monotone (y i)) →
      (∀ i k, x i k ∈ Icc (0:ℝ) (1/2)) → (∀ i k, y i k ∈ Icc (0:ℝ) (1/2)) →
      ∃ L R : Fin j → TrainData n c b,
        (∀ i, (L i).w = Trains.left a ∧ (L i).z = x i ∧
          (R i).w = Trains.right a ∧ (R i).z = y i) ∧
        ∃ F M X W, ∃ (P : ℕ → Profile) (Y : ℕ → Path) (U : Path),
        F 0 = f ∧ Relay12.Run γ K Z (c*b/G^5) L R F M X W ∧ P 0 = F j ∧
        Restarted γ J c b P Y ∧ Joined γ b Z c f P X W Y U ∧
        lastStart j + 8 ≤ 44*j ∧
        Budget 1 (lastStart j+8) (reference γ) ((Z+1)*b) U ∧
        EntropyBudget γ 1 (lastStart j+8) (reference γ) (H*j*b^3) U ∧
        Ent γ (H*j*b^3) (P 5) ∧
        let u := midSamples n (incoming γ (P 5))
        let d := midSamples n (sal γ (P 5))
        (∀ i, |(u i).1| ≤ 1/4 ∧ |Real.log (acousticC γ (u i).1 (d i))| ≤ b/8) ∧
        ∀ {C D : ℝ}, E ≤ D → Recorded γ C L R F M X W → Forward γ C D c b j a u d := by
  obtain ⟨J,G,K,Z,s,η,E,hJ,hG,hK,hZ,hs,hs',hη,hE,go⟩ := Relay12.signed hg
  obtain ⟨δ,D,hδ,hD,hst⟩ := complete hg hJ
  have hK' := zero_lt_one.trans_le hK
  refine ⟨J,G,K,Z,s,min 1 (min η δ),E,K+2*Z+5*D,hJ,hG,hK,hZ,hs,hs',by positivity,
    hE,by positivity,?_⟩
  intro n j b c f a x y hn hj hc hc' hb hb' hj' hf ha hx hy hx' hy'
  obtain ⟨hc₁,hc₂,hc₃⟩ : c ≤ 1 ∧ c ≤ η ∧ c ≤ δ := by simpa only [le_min_iff] using hc'
  have hb₁ := hb'.trans ((mul_le_of_le_one_left hc.le hs').trans hc₁)
  obtain ⟨L,R,ht,F,M,X,W,P,Y,hi,h,hp,hu,hv,hrec⟩ :=
    go hn hj hc hc₂ hb hb' hj' hf ha hx hy hx' hy'
  obtain ⟨U,hsu,he,he'⟩ := hst hj hK' hZ hc hc₁ hb
    ((mul_le_of_le_one_right hc.le hb₁).trans hc₃) h hp hu
  rw [hi] at hsu
  have hle : max (Z*b) (c*b) ≤ (Z+1)*b :=
    max_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le)
      (mul_le_mul_of_nonneg_right (hc₁.trans (le_add_of_nonneg_left hZ.le)) hb.le)
  exact ⟨L,R,ht,F,M,X,W,P,Y,U,hi,h,hp,hu,hsu,duration hj,(hsu.piece.widen hle).budget,
    he,he',hv,hrec⟩

end Glass.Stitch12

