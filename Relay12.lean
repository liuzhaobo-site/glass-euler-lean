import Unit12
import TrainPath12
import Next.ScalarTVAdd

/-! Entropy accumulates through the preceding 2j launches, whereas
the acoustic budget is reset at every launch. Right-going and left-going
passages use mutually reflected coordinates. -/
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped ENNReal Topology
namespace Glass.Relay12
open New12 New12.Trains

variable {γ b c K A B Z V ρ : ℝ} {j n : ℕ} {f g : Profile} {a : Strengths n}

def turn (u : State) : State := triple (u 0) (-u 1) (u 2)
def reverse (f : Profile) : Profile := fun x => turn (f (1-x))

@[simp] theorem twice (f : Profile) : reverse (reverse f) = f := by
  funext x
  simp only [reverse,sub_sub_cancel]
  ext i
  fin_cases i
  · rfl
  · exact neg_neg _
  · rfl

theorem turn_pressure (u : State) : pressure γ (turn u) = pressure γ u := by
  change (γ-1)/(u 0)*(u 2-(-u 1)^2/2) = _
  rw [neg_sq]
  rfl

theorem turn_entropy (u : State) : entropy γ (turn u) = entropy γ u := by
  change log (pressure γ (turn u) * u 0 ^ γ) = _
  rw [turn_pressure]
  rfl

private theorem lip : LipschitzWith 1 turn := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (u 0-v 0)^2+((-u 1- -v 1)^2+((u 2-v 2)^2+0)) ≤
    (u 0-v 0)^2+((u 1-v 1)^2+((u 2-v 2)^2+0))
  rw [show -u 1- -v 1 = -(u 1-v 1) by ring,neg_sq]

private theorem preserves : MeasurePreserving (fun x : ℝ => 1-x) (dx 1) (dx 1) := by
  have h := (volume.measurePreserving_sub_left (1:ℝ)).restrict_preimage
    (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)
  have he : (fun x : ℝ => 1-x) ⁻¹' Ioo (0:ℝ) 1 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [he] at h
  exact h

private theorem anti {E : Type} [PseudoEMetricSpace E] (w : ℝ → E) :
    eVariationOn (fun x => w (1-x)) (Ioo 0 1) ≤ eVariationOn w (Ioo 0 1) := by
  refine eVariationOn.comp_le_of_antitoneOn w (fun x => 1-x)
    (fun _ _ _ _ h => sub_le_sub_left h _) ?_
  rintro x ⟨_,_⟩
  constructor <;> linarith

theorem reverse_near {p : State} (hp : turn p = p) (hr : 0 < ρ) (hf : Near 1 p ρ f) :
    Near 1 p ρ (reverse f) := by
  let w : Profile := fun x => f (1-x)
  have htv : tv 1 w ≤ tv 1 f := by
    apply le_iInf
    rintro ⟨g,hg⟩
    have he : SliceEq 1 w (fun x => g (1-x)) := preserves.quasiMeasurePreserving.ae hg
    exact (iInf_le (fun z : {z : Profile // SliceEq 1 w z} =>
      eVariationOn z.val (Ioo 0 1)) ⟨_,he⟩).trans (anti g)
  have hw : Near 1 p ρ w := by
    refine ⟨tv_slice_integrable (htv.trans ((le_add_left le_rfl).trans hf.2)),?_⟩
    have hm : AEStronglyMeasurable (fun x => f x - p) (dx 1) :=
      hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const
    exact (add_le_add (eLpNorm_comp_measurePreserving hm preserves).le htv).trans hf.2
  change Near 1 p ρ (turn ∘ w)
  simpa only [hp,NNReal.coe_one,one_mul] using near_map hr hw lip.lipschitzOnWith

theorem reverse_amp (ha : 0 < A) (h : ampNN γ f ≤ ENNReal.ofReal A) :
    ampNN γ (reverse f) ≤ ENNReal.ofReal A := by
  have ht : Near 1 (soundPair γ (reference γ)) A (soundPair γ ∘ f) :=
    ⟨tv_slice_integrable ((le_add_left le_rfl).trans h),h⟩
  have hp : turn (soundPair γ (reference γ)) = soundPair γ (reference γ) := by
    ext i
    fin_cases i
    · rfl
    · exact neg_zero
    · rfl
  have he : soundPair γ ∘ reverse f = reverse (soundPair γ ∘ f) := by
    funext x
    simp only [Function.comp_apply,reverse,soundPair,turn_pressure]
    rfl
  change eLpNorm (fun x => (soundPair γ ∘ reverse f) x - soundPair γ (reference γ)) ∞ (dx 1) +
    tv 1 (soundPair γ ∘ reverse f) ≤ _
  rw [he]
  exact (reverse_near hp ha ht).2

def Sal (γ V : ℝ) (f : Profile) :=
  ∃ S, sal γ f =ᵐ[dx 1] S ∧ InitialScalar S (entropy γ (reference γ)) V

theorem Sal.flip (h : Sal γ V f) : Sal γ V (reverse f) := by
  obtain ⟨S,hS,hx,hv⟩ := h
  refine ⟨fun x => S (1-x),?_,?_,(anti S).trans hv⟩
  · filter_upwards [preserves.quasiMeasurePreserving.ae hS] with x h
    change entropy γ (turn (f (1-x))) = _
    rw [turn_entropy]
    exact h
  rintro x ⟨_,_⟩
  exact hx (1-x) ⟨by linarith,by linarith⟩

theorem Sal.step {U : Path} (h : Sal γ V f) (hv : 0 ≤ V) (hz : 0 ≤ Z*b^3)
    (ht : New12.TrialBounds γ b Z f U) : Sal γ (V+Z*b^3) (fun x => U 6 (x+3)) := by
  obtain ⟨S,hS,hx,hw⟩ := h
  obtain ⟨w,he,hm⟩ := ht.2.2.1 6 (by norm_num)
  refine ⟨fun x => S x + w x,?_,?_,?_⟩
  · filter_upwards [he,hS] with x hy ht
    change entropy γ (U 6 (x+3)) = S x + w x
    rw [← hy,← ht,sal]
    ring
  · intro x hxx
    have he : ENNReal.ofReal |w x| ≤ ENNReal.ofReal (Z*b^3) :=
      (show ENNReal.ofReal |w x| ≤ ⨆ y ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |w y| from le_iSup₂ (f := fun x (_ : x ∈ Ioo (0:ℝ) 1) => ENNReal.ofReal |w x|) x hxx).trans
        ((le_add_right le_rfl).trans hm)
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add (hx x hxx) ((ENNReal.ofReal_le_ofReal_iff hz).mp he))
  rw [ENNReal.ofReal_add hv hz]
  exact (scalar_tv_add S w _).trans (add_le_add hw ((le_add_left le_rfl).trans hm))

private theorem triple_var (q v s : ℝ → ℝ) :
    eVariationOn (fun x => (q x,v x,s x)) (Ioo 0 1) ≤
      eVariationOn q (Ioo 0 1) + eVariationOn v (Ioo 0 1) + eVariationOn s (Ioo 0 1) := by
  apply iSup_le
  rintro ⟨n,⟨w,hw,hm⟩⟩
  refine le_trans ?_ (add_le_add (add_le_add (eVariationOn.sum_le (f := q) (n := n) hw hm)
    (eVariationOn.sum_le (f := v) (n := n) hw hm)) (eVariationOn.sum_le (f := s) (n := n) hw hm))
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  dsimp only
  rw [Prod.edist_eq,Prod.edist_eq]
  exact max_le ((le_add_right le_rfl).trans (le_add_right le_rfl))
    (max_le ((le_add_left le_rfl).trans (le_add_right le_rfl)) (le_add_left le_rfl))

/-- Uniform control of the conserved variables from separately chosen
representatives of log pressure, velocity and entropy. -/
theorem recover (hg : 1 < γ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {A V : ℝ} {f : Profile}, 0 ≤ A → 0 ≤ V → 4*A+V ≤ 1 →
    (∀ᵐ x ∂dx 1, Physical γ (f x)) → ampNN γ f ≤ ENNReal.ofReal A → Sal γ V f →
      Near 1 (reference γ) (K*(4*A+V)) f := by
  let p := reference γ
  let P := (log (pressure γ p),p 1,entropy γ p)
  have hp : Physical γ p := physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨L,hL⟩ := ((rowGas_smooth γ).contDiffOn (s := closedBall P 1)).exists_lipschitzOnWith
    (by decide) (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨2*(L:ℝ)+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro A V f ha hv hsmall hphys hpair hsal
  have ht : Near 1 (soundPair γ p) A (soundPair γ ∘ f) :=
    ⟨tv_slice_integrable ((le_add_left le_rfl).trans hpair),hpair⟩
  obtain ⟨q,hq,hq₁,hq₂⟩ := near_components ha ht 0
  obtain ⟨v,hu,hu₁,hu₂⟩ := near_components ha ht 1
  obtain ⟨s,hs,hs₁,hs₂⟩ := hsal
  let W := fun x => (q x,v x,s x)
  let r := 4*A+V
  have hr : 0 ≤ r := by unfold r; positivity
  have hb (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖W x - P‖ ≤ r := by
    simp only [W,P,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
    exact ⟨(hq₁ _ hx).trans (by unfold r; linarith),
      (hu₁ _ hx).trans (by unfold r; linarith),(hs₁ _ hx).trans (by unfold r; linarith)⟩
  have hm : MapsTo W (Ioo 0 1) (closedBall P 1) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact (hb x hx).trans hsmall
  have hw : eVariationOn W (Ioo 0 1) ≤ ENNReal.ofReal r := by
    refine (triple_var q v s).trans ((add_le_add (add_le_add hq₂ hu₂) hs₂).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hv]
    congr 1
    unfold r
    ring
  have he : SliceEq 1 f (rowGas γ ∘ W) := by
    filter_upwards [hq,hu,hs,hphys] with x hx hy hz hp'
    change log (pressure γ (f x)) = q x at hx
    change f x 1 = v x at hy
    change entropy γ (f x) = s x at hz
    change f x = gasState γ (q x) (v x) (s x)
    rw [← hx,← hy,← hz,gasState_surj hg hp']
  have hv' : tv 1 f ≤ ENNReal.ofReal ((L:ℝ)*r) := by
    refine (iInf_le (fun z : {z : Profile // SliceEq 1 f z} =>
      eVariationOn z.val (Ioo 0 1)) ⟨_,he⟩).trans ((hL.comp_eVariationOn_le hm).trans ?_)
    rw [ENNReal.ofReal_mul L.coe_nonneg,ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right hw _
  have hi := tv_slice_integrable hv'
  refine ⟨hi,(add_le_add (show _ ≤ ENNReal.ofReal ((L:ℝ)*r) from ?_) hv').trans ?_⟩
  · rw [eLpNorm_exponent_top (f := fun x => f x - reference γ) (hi.aestronglyMeasurable.sub aestronglyMeasurable_const)]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with x hx hxx
    change ‖f x - p‖ ≤ _
    rw [hx,Function.comp_apply,show p = rowGas γ P from (gasState_surj hg hp).symm]
    exact (hL.norm_sub_le (hm hxx) (mem_closedBall_self zero_le_one)).trans
      (mul_le_mul_of_nonneg_left (hb x hxx) L.coe_nonneg)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ (2*(L:ℝ)+1)*r
    linarith only [hr]

/-- A launch in its own orientation. The initial train, launch locations
and extended entropy solution are retained. -/
structure Leg (γ Z : ℝ) {n : ℕ} {c b : ℝ} (h : TrainData n c b)
    (f g : Profile) (U : Path) : Prop where
  admissible : Admissible γ 4 8 U
  time : TimeLip 4 8 U
  data : SliceEq 4 (U 0) (fun x => New12.train γ b h.w h.z f (x-3))
  bounds : New12.TrialBounds γ b Z f U
  finish : g = fun x => U 6 (x+3)

theorem Leg.phys {h : TrainData n c b} {U : Path} (l : Leg γ Z h f g U) :
    ∀ᵐ x ∂dx 1, Physical γ (g x) := by
  obtain ⟨K,_,hk,hu⟩ := l.admissible.2.1
  rw [l.finish]
  exact New12.right_window_ae (P := fun x => Physical γ (U 6 x))
    ((hu 6 (by norm_num)).mono fun _ h => hk h)

def Cap (K Z c b : ℝ) (j k : ℕ) := K*(c*j*b^3) + k*(Z*b^3)

structure Check (γ K Z c b r : ℝ) (j k : ℕ) (f : Profile) : Prop where
  scalar : Sal γ (Cap K Z c b j k) f
  norm : Near 1 (reference γ) r f
  amp : 0 < k → ampNN γ f ≤ ENNReal.ofReal (Z*b^2)

variable {r D : ℝ} {k : ℕ}

theorem Check.flip (h : Check γ K Z c b r j k f)
    (hr : 0 < r) (hZ : 0 < Z) (hb : 0 < b) : Check γ K Z c b r j k (reverse f) := by
  have hp : turn (reference γ) = reference γ := by
    ext i
    fin_cases i
    · rfl
    · exact neg_zero
    · rfl
  exact ⟨h.scalar.flip,reverse_near hp hr h.norm,fun hk => reverse_amp (by positivity) (h.amp hk)⟩

def Reconstruct (γ D : ℝ) := ∀ {A V : ℝ} {f : Profile}, 0 ≤ A → 0 ≤ V → 4*A+V ≤ 1 →
    (∀ᵐ x ∂dx 1, Physical γ (f x)) → ampNN γ f ≤ ENNReal.ofReal A → Sal γ V f →
      Near 1 (reference γ) (D*(4*A+V)) f

theorem Check.advance (h : Check γ K Z c b r j k f) {h₀ : TrainData n c b} {U : Path}
    (l : Leg γ Z h₀ f g U) (hk : k < 2*j) (hZ : 0 < Z) (hb : 0 < b)
    (hc : 0 < c) (hK : 0 < K) (hD : 1 ≤ D) (hr : r ≤ 1) (recov : Reconstruct γ D)
    (hc' : D*(4*(Z*b^2)+Cap K Z c b j (2*j)) ≤ r) :
    Check γ K Z c b r j (k+1) g := by
  have hy : 0 ≤ Cap K Z c b j k := by unfold Cap; positivity
  have hs : Sal γ (Cap K Z c b j (k+1)) g := by
    rw [l.finish,show Cap K Z c b j (k+1) = Cap K Z c b j k + Z*b^3 by
      unfold Cap; push_cast; ring]
    exact h.scalar.step hy (by positivity) l.bounds
  have ha : ampNN γ g ≤ ENNReal.ofReal (Z*b^2) := by rw [l.finish]; exact trial_amp l.bounds
  have hz : 0 ≤ Cap K Z c b j (k+1) := by unfold Cap; positivity
  have hu : D*(4*(Z*b^2)+Cap K Z c b j (k+1)) ≤ r := by
    refine le_trans ?_ hc'
    unfold Cap
    have hD' := zero_lt_one.trans_le hD
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)))) hD'.le
  have hl := (le_mul_of_one_le_left (by positivity) hD).trans (hu.trans hr)
  have hn := recov (by positivity) hz hl l.phys ha hs
  exact ⟨hs,⟨hn.1,hn.2.trans (ENNReal.ofReal_le_ofReal hu)⟩,fun _ => ha⟩

/-- F and M are in the original orientation; the second extended path
of each pair is given in reflected coordinates. -/
structure Run (γ K Z r : ℝ) {j n : ℕ} {c b : ℝ} (L R : Fin j → TrainData n c b)
    (F : ℕ → Profile) (M : Fin j → Profile) (U W : Fin j → Path) : Prop where
  plus : ∀ i, Leg γ Z (L i) (F i.val) (M i) (U i)
  minus : ∀ i, Leg γ Z (R i) (reverse (M i)) (reverse (F (i.val+1))) (W i)
  full : ∀ k ≤ j, Check γ K Z c b r j (2*k) (F k)
  half : ∀ i, Check γ K Z c b r j (2*i.val+1) (M i)

def Launch (γ Z c b : ℝ) := ∀ {n : ℕ} (h : TrainData n c b)
  {f : Profile}, Near 1 (reference γ) b f →
    ∃ (g : Profile) (U : Path), Leg γ Z h f g U

theorem play (L R : Fin j → TrainData n c b) (hZ : 0 < Z) (hb : 0 < b)
    (hc : 0 < c) (hK : 0 < K) (hD : 1 ≤ D) (hr : 0 < r) (hr' : r ≤ 1) (hrb : r ≤ b)
    (recov : Reconstruct γ D) (hcap : D*(4*(Z*b^2)+Cap K Z c b j (2*j)) ≤ r)
    (init : Check γ K Z c b r j 0 f) (go : Launch γ Z c b) :
    ∃ F M U W, F 0 = f ∧ Run γ K Z r L R F M U W := by
  classical
  have step (k : ℕ) (g : Profile) :
      ∃ (y z : Profile) (u w : Path), ∀ hk : k < j, Check γ K Z c b r j (2*k) g →
        Leg γ Z (L ⟨k,hk⟩) g y u ∧ Leg γ Z (R ⟨k,hk⟩) (reverse y) (reverse z) w ∧
        Check γ K Z c b r j (2*k+1) y ∧ Check γ K Z c b r j (2*(k+1)) z := by
    by_cases h : k < j ∧ Check γ K Z c b r j (2*k) g
    · obtain ⟨y,u,hu⟩ := go (L ⟨k,h.1⟩)
        (f := g) ⟨h.2.norm.1,h.2.norm.2.trans (ENNReal.ofReal_le_ofReal hrb)⟩
      have hy := h.2.advance hu (by omega) hZ hb hc hK hD hr' recov hcap
      have hm := hy.flip hr hZ hb
      obtain ⟨z,w,hw⟩ := go (R ⟨k,h.1⟩)
        (f := reverse y) ⟨hm.norm.1,hm.norm.2.trans (ENNReal.ofReal_le_ofReal hrb)⟩
      have hz := hm.advance hw (by omega) hZ hb hc hK hD hr' recov hcap
      refine ⟨y,reverse z,u,w,fun _ _ => ⟨hu,by rw [twice]; exact hw,hy,?_⟩⟩
      rw [show 2*(k+1) = 2*k+1+1 by omega]
      exact hz.flip hr hZ hb
    exact ⟨g,g,fun _ => g,fun _ => g,fun hk hg => (h ⟨hk,hg⟩).elim⟩
  choose Y T U W H using step
  let F : ℕ → Profile := Nat.rec f T
  have ok (k : ℕ) (hk : k ≤ j) : Check γ K Z c b r j (2*k) (F k) := by
    induction k with
    | zero => exact init
    | succ k ih => exact (H k (F k) hk (ih (by omega))).2.2.2
  have pair (i : Fin j) := H i.val (F i.val) i.isLt (ok _ i.isLt.le)
  exact ⟨F,fun i => Y i.val (F i.val),fun i => U i.val (F i.val),
    fun i => W i.val (F i.val),rfl,fun i => (pair i).1,fun i => (pair i).2.1,
    ok,fun i => (pair i).2.2.1⟩

theorem Sal.integrable (h : Sal γ V f) : IntegrableOn (sal γ f) (Ioo 0 1) := by
  obtain ⟨S,he,_,hv⟩ := h
  have hi : Integrable S (dx 1) := bv_unit_integrable (hv.trans_lt ENNReal.ofReal_lt_top).ne
  exact hi.congr he.symm

variable {L R : Fin j → TrainData n c b} {F : ℕ → Profile} {M : Fin j → Profile}
  {U W : Fin j → Path} {C : ℝ}

theorem Run.series (h : Run γ K Z r L R F M U W)
    (hp : ∀ i, Records γ C c b (left a) (sal γ (M i)-sal γ (F i.val)))
    (hm : ∀ i, Records γ C c b (right a) (rev (sal γ (F (i.val+1))-sal γ (M i)))) :
    Series γ C c b a j (fun k => sal γ (F k)) (fun i => sal γ (M i)) :=
  ⟨(h.full 0 (Nat.zero_le _)).scalar.integrable,
    fun i => (h.full (i.val+1) i.isLt).scalar.integrable,
    fun i => (h.half i).scalar.integrable,hp,hm⟩

/-- Numerical separation of the prescribed parameter c from the smaller
radius used to start the five passages. -/
theorem scales {G s : ℝ} (hG : 1 ≤ G) (hD : 1 ≤ D) (hK : 1 ≤ K) (hZ : 0 < Z)
    (hs : s ≤ 1/(G^5*(D*(4*Z+K+2*Z)))) (hb : 0 < b) (hc : 0 < c) (hc' : c ≤ 1)
    (hb' : b ≤ s*c) (hj : (j:ℝ)*b^2 ≤ s*c) :
    let r := c*b/G^5
    0 < r ∧ r ≤ b ∧ c*j*b^3 ≤ r ∧ D*(4*(Z*b^2)+Cap K Z c b j (2*j)) ≤ r := by
  intro r
  have hg := zero_lt_one.trans_le hG
  have hk := zero_lt_one.trans_le hK
  have hd := zero_lt_one.trans_le hD
  have h₁ : b^2 ≤ s*(c*b) := by linarith only [mul_le_mul_of_nonneg_right hb' hb.le]
  have h₂ : (j:ℝ)*b^3 ≤ s*(c*b) := by linarith only [mul_le_mul_of_nonneg_right hj hb.le]
  have h₃ : c*j*b^3 ≤ s*(c*b) := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hc').trans h₂
  have h₄ : D*(4*(Z*b^2)+Cap K Z c b j (2*j)) ≤ r := by
    unfold Cap r
    push_cast
    have h₅ : (4*Z+K+2*Z)*(s*(c*b)) ≥ 4*(Z*b^2)+(K*(c*j*b^3)+2*(j:ℝ)*(Z*b^3)) := by
      linarith only [mul_le_mul_of_nonneg_left h₁ hZ.le,mul_le_mul_of_nonneg_left h₂ hZ.le,
        mul_le_mul_of_nonneg_left h₃ hk.le]
    refine (mul_le_mul_of_nonneg_left h₅ hd.le).trans ?_
    rw [le_div_iff₀ (by positivity : 0 < G^5)]
    have hh := (le_div_iff₀' (by positivity : 0 < G^5*(D*(4*Z+K+2*Z)))).mp hs
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ c*b)]
  refine ⟨by unfold r; positivity,?_,?_,h₄⟩
  · exact (div_le_self (by positivity) (one_le_pow₀ hG)).trans
      (mul_le_of_le_one_left hb.le hc')
  refine (le_mul_of_one_le_left (by positivity : 0 ≤ c*j*b^3) hK).trans ?_
  refine le_trans ?_ ((le_mul_of_one_le_left (by unfold Cap; positivity) hD).trans h₄)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ ((2*j:ℕ):ℝ)*(Z*b^3))).trans
    (le_add_of_nonneg_left (by positivity))

/-- Actual j pairs with arbitrary legal launch positions. Neither terminal
smallness nor an entropy variation estimate is an input. -/
theorem trains_sharp (hg : 1 < γ) {G : ℝ} (hG : 1 ≤ G) :
    ∃ s K Z D : ℝ, 0 < s ∧ s ≤ 1 ∧ 1 ≤ K ∧ 0 < Z ∧ 1 ≤ D ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} (L R : Fin j → TrainData n c b),
    0 < j → 0 < c → c ≤ 1 → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
    Near 1 (reference γ) (c*j*b^3) f →
    let r := D*(4*(Z*b^2)+Cap K Z c b j (2*j))
    r ≤ c*b/G^5 ∧ r ≤ D*(6*Z+K)*(b^2+j*b^3) ∧
      ∃ F M U W, F 0 = f ∧ Run γ K Z r L R F M U W := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ξ,K₀,hξ,hK₀,hq⟩ := initial_coordinates hg hp
  let K := K₀+1
  have hK : 1 ≤ K := le_add_of_nonneg_left hK₀.le
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨D,hD,recov⟩ := recover hg
  have hD' := zero_lt_one.trans_le hD
  obtain ⟨η,Z,hη,_,hZ,htrain⟩ := Walk12.train hg
    (isCompact_closedBall (Initial12.base γ) 1)
    (mem_of_superset (ball_mem_nhds _ zero_lt_one) ball_subset_closedBall)
  have hG' := zero_lt_one.trans_le hG
  let s := min 1 (min η (min ξ (1/(G^5*(D*(4*Z+K+2*Z))))))
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s,K,Z,D,hs,min_le_left _ _,hK,hZ,hD,?_⟩
  intro n j b c f L R hj hc hc' hb hb' hj' hf
  have hbs := hb'.trans (mul_le_of_le_one_right hs.le hc')
  obtain ⟨h₁,h₂,h₃⟩ : b ≤ 1 ∧ b ≤ η ∧ b ≤ ξ := by
    obtain ⟨h₁,h₂,h₃,_⟩ : b ≤ 1 ∧ b ≤ η ∧ b ≤ ξ ∧ b ≤ 1/(G^5*(D*(4*Z+K+2*Z))) := by
      simpa only [s,le_min_iff] using hbs
    exact ⟨h₁,h₂,h₃⟩
  have hcut : s ≤ 1/(G^5*(D*(4*Z+K+2*Z))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hr,hr',hi,hcap⟩ := scales hG hD hK hZ hcut hb hc hc' hb' hj'
  have hpos : 0 < c*j*b^3 := by positivity
  obtain ⟨z,he,_,_,_,_,hscalar⟩ := hq hpos (hi.trans (hr'.trans h₃)) hf
  have hle : K₀*(c*j*b^3) ≤ Cap K Z c b j 0 := by
    simp only [Cap,Nat.cast_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos.le
  have hsal : Sal γ (Cap K Z c b j 0) f :=
    ⟨sal γ z,he.mono (fun _ e => congrArg (entropy γ) e),
      fun x hx => (hscalar.1 x hx).trans hle,
      hscalar.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
  intro r
  have hstart : c*j*b^3 ≤ r := by
    refine (le_mul_of_one_le_left hpos.le hK).trans ?_
    refine le_trans ?_ ((le_mul_of_one_le_left (by unfold Cap; positivity) hD) :
      _ ≤ D*(4*(Z*b^2)+Cap K Z c b j (2*j)))
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ ((2*j:ℕ):ℝ)*(Z*b^3))).trans
      (le_add_of_nonneg_left (by positivity))
  have hsharp : r ≤ D*(6*Z+K)*(b^2+j*b^3) := by
    unfold r Cap
    push_cast
    rw [mul_assoc D (6*Z+K)]
    refine mul_le_mul_of_nonneg_left ?_ hD'.le
    have hv := mul_le_of_le_one_left (by positivity : 0 ≤ (j:ℝ)*b^3) hc'
    linarith only [mul_le_mul_of_nonneg_left hv hK'.le,show 0 ≤ K*b^2 by positivity,
      show 0 ≤ Z*b^2 by positivity,show 0 ≤ Z*(j:ℝ)*b^3 by positivity]
  refine ⟨hcap,hsharp,?_⟩
  refine play L R hZ hb hc hK' hD (hpos.trans_le hstart)
    (hcap.trans (hr'.trans h₁)) (hcap.trans hr') recov le_rfl
    ⟨hsal,⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal hstart)⟩,fun h => (lt_irrefl _ h).elim⟩ ?_
  intro n h g hg'
  obtain ⟨U,hU,hT,hI,hB⟩ := htrain h hb h₂ hc' hg'
  exact ⟨_,U,hU,hT,hI,hB,rfl⟩

theorem Check.widen {s : ℝ} (h : Check γ K Z c b r j k f) (hs : r ≤ s) :
    Check γ K Z c b s j k f :=
  ⟨h.scalar,⟨h.norm.1,h.norm.2.trans (ENNReal.ofReal_le_ofReal hs)⟩,h.amp⟩

theorem trains (hg : 1 < γ) {G : ℝ} (hG : 1 ≤ G) :
    ∃ s K Z : ℝ, 0 < s ∧ s ≤ 1 ∧ 1 ≤ K ∧ 0 < Z ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} (L R : Fin j → TrainData n c b),
    0 < j → 0 < c → c ≤ 1 → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
    Near 1 (reference γ) (c*j*b^3) f →
      ∃ F M U W, F 0 = f ∧ Run γ K Z (c*b/G^5) L R F M U W := by
  obtain ⟨s,K,Z,D,hs,hs',hK,hZ,_,h⟩ := trains_sharp hg hG
  refine ⟨s,K,Z,hs,hs',hK,hZ,?_⟩
  intro n j b c f L R hj hc hc' hb hb' hj' hf
  obtain ⟨hr,_,F,M,U,W,hi,hu⟩ := h L R hj hc hc' hb hb' hj' hf
  exact ⟨F,M,U,W,hi,hu.plus,hu.minus,fun k hk => (hu.full k hk).widen hr,
    fun i => (hu.half i).widen hr⟩

/-- The remaining (5.10) input is stated on the actual extended paths
in their respective launch coordinates. -/
def Recorded (γ C : ℝ) {j n : ℕ} {c b : ℝ} (L R : Fin j → TrainData n c b)
    (F : ℕ → Profile) (M : Fin j → Profile) (U W : Fin j → Path) : Prop :=
  (∀ i, Records γ C c b (L i).w (sal γ (fun x => U i 6 (x+3)) - sal γ (F i.val))) ∧
  ∀ i, Records γ C c b (R i).w (sal γ (fun x => W i 6 (x+3)) - sal γ (reverse (M i)))

theorem Run.recorded (h : Run γ K Z r L R F M U W)
    (hl : ∀ i, (L i).w = left a) (hr : ∀ i, (R i).w = right a)
    (rec : Recorded γ C L R F M U W) :
    Series γ C c b a j (fun k => sal γ (F k)) (fun i => sal γ (M i)) := by
  apply h.series
  · intro i
    rw [← hl i,(h.plus i).finish]
    exact rec.1 i
  intro i
  have he : rev (sal γ (F (i.val+1))-sal γ (M i)) =
      sal γ (reverse (F (i.val+1))) - sal γ (reverse (M i)) := by
    funext x
    simp only [rev,sal,reverse,Pi.sub_apply,turn_entropy]
  rw [← hr i,he,(h.minus i).finish]
  exact rec.2 i

theorem Run.first (h : Run γ K Z r L R F M U W) (hK : K ≤ D)
    (hc : 0 < c) (hb : 0 < b) :
    ∃ z, sal γ (F 0) =ᵐ[dx 1] z ∧ eVariationOn z (Ioo 0 1) ≤ ENNReal.ofReal (D*c*j*b^3) := by
  obtain ⟨z,he,_,hv⟩ := (h.full 0 (Nat.zero_le _)).scalar
  refine ⟨z,he,hv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  simp only [Cap,mul_zero,Nat.cast_zero,zero_mul,add_zero]
  linarith only [mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ c*j*b^3)]

theorem Run.last (h : Run γ K Z r L R F M U W) (hZ : Z ≤ D) (hj : 0 < j) :
    Near 1 (reference γ) r (F j) ∧ ampNN γ (F j) ≤ ENNReal.ofReal (D*b^2) :=
  ⟨(h.full j le_rfl).norm,((h.full j le_rfl).amp (by omega)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hZ (sq_nonneg _)))⟩

/-- Complete profile iteration for prescribed legal trains. The five
passages and the grid speed bounds do not use the main-shock records.
Those records are needed for the entropy modulation part of Forward. -/
theorem combine (hg : 1 < γ) :
    ∃ J G K Z s η E : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < Z ∧ 0 < s ∧ s ≤ 1 ∧
    0 < η ∧ 0 < E ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} (L R : Fin j → TrainData n c b),
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f →
      ∃ F M U W, ∃ (P : ℕ → Profile) (Y : ℕ → Path),
        F 0 = f ∧ Run γ K Z (c*b/G^5) L R F M U W ∧ P 0 = F j ∧
        Restarted γ J c b P Y ∧
        let u := midSamples n (incoming γ (P 5))
        let d := midSamples n (sal γ (P 5))
        (∀ i, |(u i).1| ≤ 1/4 ∧ |log (acousticC γ (u i).1 (d i))| ≤ b/8) ∧
        ∀ {a : Strengths n} {C D : ℝ}, E ≤ D →
          (∀ i, (L i).w = left a) → (∀ i, (R i).w = right a) →
          Recorded γ C L R F M U W → Forward γ C D c b j a u d := by
  obtain ⟨J,G,α,hJ,hG,hα,hfive⟩ := Unit12.five hg
  obtain ⟨s,K,Z,hs,hs',hK,hZ,hgo⟩ := trains hg hG
  obtain ⟨ζ,E,hζ,hE,hprep⟩ := Trains.prepare hg hJ
  obtain ⟨ξ,Q,hξ,hQ,hgrid⟩ := speed_test hg
  let η := min 1 (min α (min ζ (min ξ (1/(16*Q)))))
  refine ⟨J,G,K,Z,s,η,max E (max K Z),hJ,hG,hK,hZ,hs,hs',by unfold η; positivity,
    hE.trans_le (le_max_left _ _),?_⟩
  intro n j b c f L R hn hj hc hc' hb hb' hj' hf
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ : c ≤ 1 ∧ c ≤ α ∧ c ≤ ζ ∧ c ≤ ξ ∧ c ≤ 1/(16*Q) := by
    simpa only [η,le_min_iff] using hc'
  have hb₀ := hb'.trans ((mul_le_of_le_one_left hc.le hs').trans h₀)
  have hbc := mul_le_of_le_one_right hc.le hb₀
  have hG' := zero_lt_one.trans_le hG
  obtain ⟨F,M,U,W,hi,h⟩ := hgo L R hj hc h₀ hb hb' hj' hf
  have hcut : G^5*(c*b/G^5) ≤ c*b := by rw [mul_div_cancel₀ _ (by positivity : G^5 ≠ 0)]
  obtain ⟨P,Y,hp,hu,_⟩ := hfive hb hb₀ (by positivity) hcut h₁ (h.full j le_rfl).norm
  refine ⟨F,M,U,W,P,Y,hi,h,hp,hu,?_,?_⟩
  · intro i
    obtain ⟨hq,hχ⟩ := hgrid hn (mul_pos hc hb) (hbc.trans h₃) hu.final i
    have hq' := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 16*Q)).mp h₄) hb.le
    exact ⟨hq.trans (by linarith only [hq',hb₀]),hχ.trans (by linarith only [hq'])⟩
  intro a C D hd hl hr hrec
  obtain ⟨he,hk,hz⟩ : E ≤ D ∧ K ≤ D ∧ Z ≤ D := by simpa only [max_le_iff] using hd
  exact hprep he (hbc.trans h₂) (h.recorded hl hr hrec) (h.first hk hc hb)
    (by rw [hp]) (by rw [hp]; exact (h.last hz hj).2) hu.toChain

/-- Positive and reversed negative parts of any admissible signed
amplitude vector, at any prescribed monotone locations. -/
theorem signed (hg : 1 < γ) :
    ∃ J G K Z s η E : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < Z ∧ 0 < s ∧ s ≤ 1 ∧
    0 < η ∧ 0 < E ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} {a : Strengths n}
      {x y : Fin j → Fin n → ℝ},
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f →
      ‖a‖ ≤ √c*b → (∀ i, Monotone (x i)) → (∀ i, Monotone (y i)) →
      (∀ i k, x i k ∈ Icc (0:ℝ) (1/2)) → (∀ i k, y i k ∈ Icc (0:ℝ) (1/2)) →
      ∃ L R : Fin j → TrainData n c b,
        (∀ i, (L i).w = left a ∧ (L i).z = x i ∧ (R i).w = right a ∧ (R i).z = y i) ∧
        ∃ F M U W, ∃ (P : ℕ → Profile) (Y : ℕ → Path),
        F 0 = f ∧ Run γ K Z (c*b/G^5) L R F M U W ∧ P 0 = F j ∧
        Restarted γ J c b P Y ∧
        let u := midSamples n (incoming γ (P 5))
        let d := midSamples n (sal γ (P 5))
        (∀ i, |(u i).1| ≤ 1/4 ∧ |log (acousticC γ (u i).1 (d i))| ≤ b/8) ∧
        ∀ {C D : ℝ}, E ≤ D → Recorded γ C L R F M U W → Forward γ C D c b j a u d := by
  obtain ⟨J,G,K,Z,s,η,E,hJ,hG,hK,hZ,hs,hs',hη,hE,go⟩ := combine hg
  refine ⟨J,G,K,Z,s,η,E,hJ,hG,hK,hZ,hs,hs',hη,hE,?_⟩
  intro n j b c f a x y hn hj hc hc' hb hb' hj' hf ha hx hy hx' hy'
  let d := fun i => Trains.pair ha (hx i) (hy i) (hx' i) (hy' i)
  let L := fun i => (d i).1
  let R := fun i => (d i).2
  obtain ⟨F,M,U,W,P,Y,hi,h,hp,hu,hv,hrec⟩ := go L R hn hj hc hc' hb hb' hj' hf
  refine ⟨L,R,fun _ => ⟨rfl,rfl,rfl,rfl⟩,F,M,U,W,P,Y,hi,h,hp,hu,hv,?_⟩
  intro C D hD hR
  exact hrec hD (fun _ => rfl) (fun _ => rfl) hR

end Glass.Relay12

