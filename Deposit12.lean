import Quiet12

/-! §5. Spatial entropy deposited by the main shock. Its flight
intervals telescope to a constant and the actual main vertex steps.
Only the initial displacement and the auxiliary fronts leave L¹ errors. -/
noncomputable section
open Finset Real MeasureTheory Filter
open scoped ENNReal
namespace Glass.TrainMesh12.Passage
open New12 Initial12 Evolution12 Interaction12 Walk12 Walk12.Chain
open scoped Classical

variable {γ δ ε C L V η r c b y : ℝ} {K : Set Point} {n m k z : ℕ}
  {d : TrainData n c b} {U : Path} {M : ℝ → ℝ}
  (a : Passage d K γ δ ε C L V η r m U M)

def swept (v : ℕ) (j : Fin (a.x.b v).m) (f : SliceFront) (y : ℝ) :=
  (Set.Ico (min (a.entry v j) (a.exitAt v j)) (max (a.entry v j) (a.exitAt v j))).indicator
    (fun _ => jump γ f.shockMass) y

def increment (v : ℕ) (y : ℝ) :=
  if a.atVertex v ≤ y then jump γ (a.modulus (v+1)) - jump γ (a.modulus v) else 0

def baseStep (v : ℕ) (y : ℝ) :=
  if M (a.x.t v)-3 ≤ y then jump γ (a.modulus v) else 0

def segment (k v : ℕ) (y : ℝ) :=
  a.baseStep v y + (if v < k then a.increment v y - a.baseStep (v+1) y else 0)

private theorem surge {f : SliceFront} (hf : orientation f = -1) : f.shockMass = size f := by
  cases f with
  | auxiliary e => simp [orientation,family] at hf
  | wave p i s =>
    have hi : i = 2 := by fin_cases i <;> simp [orientation,family] at hf ⊢
    subst i
    have hs : s < 0 := by
      by_contra! hn
      norm_num [orientation,family,shock,hn] at hf
    simp [SliceFront.shockMass,size,SliceFront.physicalMass,SliceFront.extra,
      abs_of_neg hs,max_eq_left (neg_pos.mpr hs).le]

theorem main_swept (hη : η ≤ 1/4) (cut : a.x.Cut k)
    {v : ℕ} (hv : v ≤ k) (j : Fin (a.x.b v).m)
    (hj : j.val = a.p.walk.labels.loc v a.mainKey) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    a.swept v j ((a.x.b v).f j) y = a.segment k v y := by
  have hk := hv.trans cut.index
  have ht := Cut.before a.p.walk cut hv
  obtain ⟨l,hl,ho,_,_,_,hp⟩ := a.motion.rows v hk ht.2
  obtain rfl : j = l := Fin.ext (hj.trans hl)
  have htime := (a.p.walk.rows v hk).time
  have hpos : a.entry v j = M (a.x.t v)-3 := by
    unfold entry stop
    rw [min_eq_left (ht.2.trans (by norm_num)),hp _ ht ⟨le_rfl,htime⟩]
  have hm : a.modulus v = size ((a.x.b v).f j) := by simp [modulus,← hj,atSite]
  have hle := a.forward hk j (jump_data (a.p.walk.rows v hk).legal j ho).1
  have hproj : a.swept v j ((a.x.b v).f j) y =
      a.baseStep v y - if a.exitAt v j ≤ y then jump γ (a.modulus v) else 0 := by
    rw [swept,min_eq_left hle,max_eq_right hle,surge ho,← hm,baseStep,← hpos]
    by_cases he : a.exitAt v j ≤ y
    · simp [Set.indicator,he,hle.trans he,he.not_gt]
    simp [Set.indicator,he,lt_of_not_ge he]
  rw [hproj,segment]
  rcases hv.eq_or_lt with e|e
  · subst v
    have hlt := hy.2.trans_le (a.beyond hη cut j hj)
    simp [hlt.not_ge]
  have ht' := Cut.before a.p.walk cut e
  have he : a.exitAt v j = a.atVertex v := by
    unfold exitAt atVertex stop
    rw [min_eq_left (ht'.2.trans (by norm_num)),hp _ ht' ⟨htime,le_rfl⟩]
  rw [he,ite_eq_left e,increment]
  unfold baseStep
  unfold atVertex
  by_cases h : M (a.x.t (v+1))-3 ≤ y <;> simp only [h,↓reduceIte] <;> ring

theorem row_deposit (hη : η ≤ 1/4) (cut : a.x.Cut k)
    {v : ℕ} (hv : v ≤ a.x.n) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    (∑ j, a.swept v j ((a.x.b v).f j) y) =
      (∑ j, a.swept v j (if a.omitSlot k v j then .auxiliary 0 else (a.x.b v).f j) y) +
      (if v ≤ k then a.segment k v y else 0) := by
  by_cases h : v ≤ k
  · obtain ⟨j,hj,_⟩ := a.motion.rows v hv (Cut.before a.p.walk cut h).2
    rw [ite_eq_left h,← a.main_swept hη cut h j hj.symm hy,
      ← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => a.swept v i
        (if a.omitSlot k v i then .auxiliary 0 else (a.x.b v).f i) y) (mem_univ j)]
    have hj' : a.omitSlot k v j := by rw [omitSlot,ite_eq_left h]; exact hj.symm
    have he : a.swept v j (.auxiliary 0) y = 0 := by
      simp [swept,SliceFront.shockMass,Set.indicator]
    rw [ite_eq_left hj',he,zero_add,add_comm _ (a.swept v j _ _)]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hne : ¬ a.omitSlot k v i := by
      rw [omitSlot,ite_eq_left h]
      exact fun e => (mem_erase.mp hi).1 (Fin.ext (e.trans hj))
    rw [ite_eq_right hne]
  rw [ite_eq_right h,add_zero]
  apply sum_congr rfl
  intro i _
  split
  next he =>
    rw [omitSlot,ite_eq_right h] at he
    have hn := a.forward hv i he.1
    have hlt := hy.2.trans_le he.2
    simp [swept,min_eq_left hn,Set.indicator,hlt.not_ge]
  rfl

theorem deposit_eq (hη : η ≤ 1/4) (cut : a.x.Cut k) (hz : a.EndSix z)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    (a.ledger z).deposited γ y =
      (a.others k z).deposited γ y + (a.baseStep 0 y + a.mainSteps k y) := by
  have hkz : k ≤ z := by
    by_contra! hh
    have hl := (a.p.walk.time_mono (show z+1 ≤ k from hh)
      (cut.index.trans (Nat.le_succ _))).trans cut.time
    linarith only [hl,hz.time.2]
  have he : (∑ v ∈ range (z+1), if v ≤ k then a.segment k v y else 0) =
      ∑ v ∈ range (k+1), a.segment k v y := by
    rw [← sum_filter]
    congr 1
    ext v
    simp
    omega
  have hsum : (∑ v ∈ range k, a.segment k v y) =
      (a.baseStep 0 y-a.baseStep k y) + a.mainSteps k y := by
    have hs : a.mainSteps k y = ∑ v ∈ range k, a.increment v y :=
      Fin.sum_univ_eq_sum_range (fun v => a.increment v y) k
    rw [hs,← sum_range_sub' (fun v => a.baseStep v y) k,← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    rw [segment,ite_eq_left (mem_range.mp hv)]
    ring
  have hstep := fun v (hv : v ∈ range (z+1)) =>
    a.row_deposit hη cut ((Nat.le_of_lt_succ (mem_range.mp hv)).trans hz.index) hy
  have h₁ := sum_congr rfl hstep
  rw [sum_add_distrib,he,sum_range_succ (f := fun v => a.segment k v y),hsum,
    show a.segment k k y = a.baseStep k y by simp [segment]] at h₁
  rw [show a.baseStep 0 y - a.baseStep k y + a.mainSteps k y + a.baseStep k y =
      a.baseStep 0 y + a.mainSteps k y by ring] at h₁
  exact h₁


def remainder (k z : ℕ) (y : ℝ) :=
  (a.others k z).deposited γ y + jump γ (a.modulus 0)

def gain (k z : ℕ) (y : ℝ) := a.remainder k z y + a.mainSteps k y

theorem remainder_bound (hg : 1 < γ) (hη : η ≤ 1/4)
    (cut : a.x.Cut k) (hz : a.EndSix z) (hB : a.otherBudget ≤ 1/2) :
    eVariationOn (a.remainder k z) (Set.Ioo 0 1) ≤
      ENNReal.ofReal (16*shockCoeff γ*a.otherBudget^3) := by
  refine (scalar_tv_add ((a.others k z).deposited γ) (fun _ => jump γ (a.modulus 0)) _).trans ?_
  rw [eVariationOn.constant_on (f := fun _ : ℝ => jump γ (a.modulus 0)) (by simp [Set.Subsingleton]),add_zero]
  exact a.other_variation hg hη cut hz hB

theorem gain_integrable (hg : 1 < γ) (hη : η ≤ 1/4)
    (cut : a.x.Cut k) (hz : a.EndSix z) (hB : a.otherBudget ≤ 1/2) :
    Integrable (a.gain k z) (dx 1) := by
  have h : BoundedVariationOn (a.mainSteps k) (Set.Ioo 0 1) := by
    unfold mainSteps Gain12.steps
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVariationOn.mono _ (Set.subset_univ _)).trans (vertex_variation _ _).2)
  exact (bv_unit_integrable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (a.remainder_bound hg hη cut hz hB))).add (bv_unit_integrable h)

def physicalGain (γ : ℝ) (U : Path) (y : ℝ) := entropy γ (U 6 (y+3)) - entropy γ (U 0 (y+3))

theorem gain_error (hg : 1 < γ) (hη : η ≤ 1/4)
    (cut : a.x.Cut k) (hz : a.EndSix z) (hm : mass a.a ≤ 1/2) :
    Integrable (a.gain k z - physicalGain γ U) (dx 1) ∧
    (∫ y, |a.gain k z y - physicalGain γ U y| ∂dx 1) ≤
      16 * ((1/2:ℝ)^(m+1)*(2*mass a.a)) + 2*shockCoeff γ*η := by
  let u := max 0 (M 0-3)
  let E := (Set.Ioo 0 u).indicator (fun _ => jump γ (a.modulus 0))
  let P := a.ledger z
  have hu : u ≤ η := by
    unfold u
    rw [a.motion.start]
    exact max_le ((abs_nonneg _).trans a.q.front.2.2.2) (abs_le.mp a.q.front.2.2.2).2
  have hsub : Set.Ioo 0 u ⊆ Set.Ioo 0 1 :=
    Set.Ioo_subset_Ioo_right (hu.trans (by linarith only [hη]))
  have hi : Integrable E (dx 1) :=
    (integrableOn_const (by simp : volume (Set.Ioo (0:ℝ) 1) ≠ ⊤)).indicator measurableSet_Ioo
  have hmass : 0 ≤ mass a.a := sum_nonneg fun _ _ => (sizes _).1
  have hp : 0 ≤ a.p.run.aux := by rw [a.aux_size]; positivity
  obtain ⟨hi',hb⟩ := EntropyRows.residual (a.ledger_valid hg hz) (by norm_num) hp
  have he : a.gain k z - physicalGain γ U =ᵐ[dx 1] E - (P.changeS - P.deposited γ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have he : E y = jump γ (a.modulus 0) - a.baseStep 0 y := by
      unfold E baseStep u
      rw [a.p.walk.start]
      by_cases h : M 0-3 ≤ y
      · simp [Set.indicator,h,not_lt.mpr (max_le hy.1.le h)]
      simp [Set.indicator,h,hy.1,(lt_of_not_ge h).trans_le (le_max_right (0:ℝ) _)]
    simp only [Pi.sub_apply,gain,remainder,he,P,a.deposit_eq hη cut hz hy,
      a.ledger_change hz,physicalGain]
    ring
  have hh : |jump γ (a.modulus 0)| ≤ 2*shockCoeff γ := by
    have h₁ : a.modulus 0 ≤ mass a.a := by
      rw [a.modulus_zero,← a.p.stock,a.p.walk.initial]
      exact single_le_sum (f := fun j => size ((a.x.b 0).f j))
        (fun _ _ => (sizes _).1) (mem_univ _)
    have h₂ : 0 ≤ a.modulus 0 := by rw [a.modulus_zero]; exact (sizes _).1
    have h₃ := h₁.trans hm
    have h₄ := shockCoeff_pos hg
    exact (small_jump hg h₂ h₃).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ h₂ (by linarith only [h₃])))
  have hE : (∫ y, |E y| ∂dx 1) ≤ 2*shockCoeff γ*η := by
    have h0 : 0 ≤ u := le_max_left _ _
    have eq : (fun y => |E y|) =
        (Set.Ioo 0 u).indicator (fun _ => |jump γ (a.modulus 0)|) := by
      funext y
      simp only [E,Set.indicator]
      split <;> simp
    rw [eq,dx,integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset hsub,
      setIntegral_const,Real.volume_real_Ioo_of_le h0,sub_zero,smul_eq_mul,mul_comm]
    exact mul_le_mul hh hu h0 ((abs_nonneg _).trans hh)
  refine ⟨(hi.sub hi').congr he.symm,?_⟩
  have hh' := (hi.sub hi').congr he.symm
  rw [a.aux_size] at hb
  refine (integral_mono_ae hh'.abs (hi.abs.add hi'.abs) ?_).trans ?_
  · filter_upwards [he] with y hy
    rw [hy]
    exact abs_sub _ _
  simp only [Pi.add_apply]
  rw [integral_add hi.abs hi'.abs]
  change (∫ y, |E y| ∂dx 1) + (∫ y, |P.changeS y - P.deposited γ y| ∂dx 1) ≤ _
  unfold P
  linarith only [hE,hb]

end Glass.TrainMesh12.Passage

