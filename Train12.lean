import Next.TrainScales
import Paper.Sections.SpaceScale

/-!
12-page manuscript §5. A train is inserted on (-3,0); the data
on (0,1) are arbitrary within the essential BV budget. The translated
Cauchy interval is (0,4). Old train strengths and gas coordinates are reused.
-/
open Set MeasureTheory Real Metric
open scoped ContDiff ENNReal
namespace Glass.New12

variable {n : ℕ}

/-- n = N-1 internal cell edges. Endpoint representatives use the
background state, and give the same interior data classes. -/
noncomputable def train (γ b : ℝ) (w z : Fin n → ℝ) (f : Profile) : Profile :=
  fun x => if x ∈ Ioo (0:ℝ) 1 then f x else
    if x ∈ Ioo (-3:ℝ) 0 then trainState γ (trainQ b w z x) else reference γ

theorem train_spec {γ b : ℝ} (hg : 1 < γ) (w z : Fin n → ℝ) (f : Profile) :
    (∀ x ∈ Ioo (0:ℝ) 1, train γ b w z f x = f x) ∧
    (∀ x ∉ Icc (-3:ℝ) 1, train γ b w z f x = reference γ) ∧
    ∀ x ∈ Ioo (-3:ℝ) 0,
      Physical γ (train γ b w z f x) ∧
      entropy γ (train γ b w z f x) = entropy γ (reference γ) ∧
      log (pressure γ (train γ b w z f x)) = trainQ b w z x ∧
      train γ b w z f x 1 = trainQ b w z x := by
  refine ⟨fun x hx => by simp [train,hx],?_,?_⟩
  · intro x hx
    have h₁ : x ∉ Ioo (0:ℝ) 1 := fun h => hx ⟨by linarith [h.1],h.2.le⟩
    have h₂ : x ∉ Ioo (-3:ℝ) 0 := fun h => hx ⟨h.1.le,by linarith [h.2]⟩
    simp [train,h₁,h₂]
  intro x hx
  have h₁ : x ∉ Ioo (0:ℝ) 1 := fun h => hx.2.not_ge h.1.le
  rw [train,ite_eq_right h₁,ite_eq_left hx,trainState]
  exact ⟨gasState_physical hg _ _ _,gasState_entropy hg _ _ _,
    by rw [gasState_pressure hg,log_exp],rfl⟩

private theorem padded_window {p : State} {a : ℝ} {f : Profile}
    (ha : 0 ≤ a) (hf : Near 1 p a f) :
    ∃ u : Profile, SliceEq 1 f u ∧ u 0 = p ∧ u 1 = p ∧
      (∀ x, ‖u x - p‖ ≤ a) ∧ eVariationOn u univ ≤ ENNReal.ofReal (4*a) := by
  obtain ⟨g,he,hg,hv⟩ := small_rep ha hf
  let u := fun x => if x ∈ Ioo (0:ℝ) 1 then g x else p
  have h (x : ℝ) : ‖u x - p‖ ≤ a := by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · simpa only [u,ite_eq_left hx] using hg x
    · simpa only [u,ite_eq_right hx,sub_self,norm_zero] using ha
  have hu : EqOn u g (Ioo 0 1) := fun _ hx => ite_eq_left hx
  refine ⟨u,?_,by simp [u],by simp [u],h,?_⟩
  · unfold SliceEq dx at he ⊢
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with x hx hmem
    exact hx.trans (hu hmem).symm
  · rw [show 4*a = 2*a+2*a by ring]
    exact tail_variation ha (by positivity) (fun _ hx => ite_eq_right hx) h
      ((eVariationOn.congr hu).le.trans hv)

theorem join_window {p : State} {a b : ℝ} {f g : Profile} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Near 1 p a f) (hg : Near 1 p b g) :
    Near 4 p (5*(a+b)) (fun x => if x < 3 then f (x/3) else g (x-3)) := by
  obtain ⟨u,hu,_,hu₁,hua,huv⟩ := padded_window ha hf
  obtain ⟨v,hv,hv₀,_,hva,hvv⟩ := padded_window hb hg
  let w := fun x : ℝ => if x < 3 then u (x/3) else v (x-3)
  have h₁ : EqOn w (u ∘ fun x => x/3) (Icc 0 3) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl|hlt
    · norm_num [w,hv₀,hu₁]
    · exact ite_eq_left hlt
  have h₂ : EqOn w (v ∘ fun x => x-3) (Icc 3 4) :=
    fun _ hx => ite_eq_right (not_lt.mpr hx.1)
  have hw : Near 4 p (5*(a+b)) w := by
    refine near_limit (a := a+b) ⟨add_nonneg ha hb,by linarith⟩ ?_ ?_
    · intro x
      unfold w
      split
      · exact (hua (x/3)).trans (le_add_of_nonneg_right hb)
      · exact (hva _).trans (le_add_of_nonneg_left ha)
    · have he := eVariationOn.Icc_add_Icc w (by norm_num : (0:ℝ) ≤ 3)
        (show (3:ℝ) ≤ 4 by norm_num) (mem_univ (3:ℝ))
      simp only [univ_inter] at he
      refine (eVariationOn.mono w Ioo_subset_Icc_self).trans ?_
      rw [← he,eVariationOn.congr h₁,eVariationOn.congr h₂,
        show 5*(a+b)-(a+b) = 4*a+4*b by ring,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add ((eVariationOn.comp_le_of_monotoneOn u (fun x : ℝ => x/3)
        (fun _ _ _ _ h => div_le_div_of_nonneg_right h (by norm_num))
        (mapsTo_univ _ _)).trans huv)
        ((eVariationOn.comp_le_of_monotoneOn v (fun x : ℝ => x-3)
          (fun _ _ _ _ h => sub_le_sub h le_rfl) (mapsTo_univ _ _)).trans hvv)
  refine near_slice_eq hw ?_
  have hmap : MapsTo (fun x : ℝ => x + -3) (Ioo 3 4) (Ioo 0 1) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have ht : ∀ᵐ x ∂volume.restrict (Ioo (3:ℝ) 4), g (x-3) = v (x-3) :=
    ((measurePreserving_add_right volume (-3 : ℝ)).quasiMeasurePreserving.restrict
      hmap).ae_eq_comp hv
  have hsu : ∀ᵐ x ∂dx 3, f (x/3) = u (x/3) := by
    simpa only [mul_one] using scale_ae (L := 1) (P := fun x => f x = u x)
      (by norm_num : (0:ℝ) < 3) hu
  unfold dx at hsu
  unfold SliceEq dx
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsu,
    (ae_restrict_iff' measurableSet_Ioo).mp ht,volume.ae_ne (3:ℝ)] with x hx hy hn hmem
  rcases lt_or_gt_of_ne hn with h|h
  · simp only [w,ite_eq_left h,(hx ⟨hmem.1,h⟩)]
  · simp only [w,ite_eq_right (not_lt.mpr h.le),(hy ⟨h,hmem.2⟩)]

theorem train_left_near {γ : ℝ} (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {b c : ℝ} (h : TrainData n c b), 0 ≤ b → b ≤ 1 → c ≤ 1 →
      Near 1 (reference γ) (C*b) (fun x => trainState γ (trainQ b h.w h.z (3*x-3))) := by
  have hd : ContDiff ℝ 1 (trainState γ) :=
    ((rowGas_smooth γ).comp
      (show ContDiff ℝ ∞ (fun q : ℝ => (q,q,entropy γ (reference γ))) by fun_prop)).of_le
      (by decide)
  obtain ⟨D,hD⟩ := hd.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (0:ℝ)) (b := 2))
  refine ⟨3*(D:ℝ)+1,by positivity,?_⟩
  intro n b c h hb hb' hc
  obtain ⟨hm,hr,_⟩ := train_profile h hb hc
  have hmono : AntitoneOn (fun x => trainQ b h.w h.z (3*x-3)) (Ioo 0 1) :=
    fun _ _ _ _ hxy => hm (by linarith only [hxy])
  have hto : MapsTo (fun x => trainQ b h.w h.z (3*x-3)) (Ioo 0 1) (Icc b (2*b)) :=
    fun _ _ => hr _
  have hv : eVariationOn (fun x => trainQ b h.w h.z (3*x-3)) (Ioo (0:ℝ) 1) ≤
      ENNReal.ofReal b :=
    (eVariationOn.comp_le_of_antitoneOn id _ hmono hto).trans_eq
      (by rw [eVariationOn_id_Icc,show 2*b-b = b by ring])
  have hx (x) : trainQ b h.w h.z (3*x-3) ∈ Icc (0:ℝ) 2 :=
    ⟨hb.trans (hr _).1,(hr _).2.trans (by linarith only [hb'])⟩
  have hbD : 0 ≤ (D:ℝ)*b := by positivity
  refine near_limit (a := D*(2*b)) ⟨by positivity,by linarith only [hbD,hb]⟩ ?_ ?_
  · intro x
    have hh := hD.norm_sub_le (hx x) (show (0:ℝ) ∈ Icc 0 2 by norm_num)
    rw [train_zero hg,sub_zero,Real.norm_eq_abs,abs_of_nonneg (hx x).1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hr _).2 D.coe_nonneg)
  have hh := hD.comp_eVariationOn_le (show MapsTo
    (fun x => trainQ b h.w h.z (3*x-3)) (Ioo 0 1) (Icc 0 2) from fun x _ => hx x)
  refine hh.trans ((mul_le_mul_right hv _).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul D.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hb])

theorem train_near {γ : ℝ} (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {b c : ℝ} {f : Profile} (h : TrainData n c b),
      0 ≤ b → b ≤ 1 → c ≤ 1 → Near 1 (reference γ) b f →
      Near 4 (reference γ) (C*b) (fun x => train γ b h.w h.z f (x-3)) := by
  obtain ⟨C,hC,H⟩ := train_left_near hg
  refine ⟨5*(C+1),by positivity,?_⟩
  intro n b c f h hb hb' hc hf
  rw [show 5*(C+1)*b = 5*(C*b+b) by ring]
  refine near_slice_eq (join_window (mul_nonneg hC.le hb) hb (H h hb hb' hc) hf) ?_
  unfold SliceEq dx
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (volume.ae_ne (3:ℝ))]
    with x hx hne
  rcases lt_or_gt_of_ne hne with h₁|h₁
  · have hl : x-3 ∈ Ioo (-3:ℝ) 0 := ⟨by linarith [hx.1],by linarith⟩
    have hr : x-3 ∉ Ioo (0:ℝ) 1 := fun h => hl.2.not_ge h.1.le
    simp [train,h₁,hr,hl,show 3*(x/3) = x by ring]
  · have hr : x-3 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith [hx.2]⟩
    simp [train,hr,not_lt.mpr h₁.le]

theorem train_scales {γ : ℝ} (hg : 1 < γ) {ε : ℝ} (he : 0 < ε) :
    ∃ η R : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < R ∧
      ∀ {n : ℕ} {c b : ℝ} {f : Profile} (h : TrainData n c b),
      0 < b → b ≤ η → c ≤ 1 → Near 1 (reference γ) b f →
      let p := reference γ
      let g := fun x => train γ b h.w h.z f (x-3)
      Near 4 p ε g ∧ initialSize p (fun y => g (4*y)) ∈ Icc 0 (R*b) ∧
      initialSize (soundPair γ p) (fun y => soundPair γ (g (4*y))) ∈ Icc 0 (R*b) := by
  obtain ⟨C,hC,H⟩ := train_near hg
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨r,hr,hD⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨D,hD'⟩ := ((soundPair_smooth γ).mono hD).exists_lipschitzOnWith
    (by decide) (convex_closedBall (reference γ) r) (isCompact_closedBall _ _)
  let η := min 1 (min (ε/C) (r/C))
  refine ⟨η,((D:ℝ)+1)*C,by unfold η; positivity,min_le_left _ _,by positivity,?_⟩
  intro n c b f h hb hb' hc hf p g
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb'
  have hε := (le_div_iff₀' hC).mp (le_min_iff.mp hb₂).1
  have hr' := (le_div_iff₀' hC).mp (le_min_iff.mp hb₂).2
  have hw := H h hb.le hb₁ hc hf
  have hu := window_near (U := fun _ => g) (by norm_num : (0:ℝ) < 4) hw
  have hx := near_map (mul_pos hC hb) hu (hD'.mono (closedBall_subset_closedBall hr'))
  obtain ⟨hv,hv',_⟩ := exact_initial_size (mul_pos hC hb).le hu
  obtain ⟨ha,ha',_⟩ := exact_initial_size (mul_nonneg D.coe_nonneg (mul_pos hC hb).le) hx
  refine ⟨⟨hw.1,hw.2.trans (ENNReal.ofReal_le_ofReal hε)⟩,⟨hv,hv'.trans ?_⟩,ha,ha'.trans ?_⟩
  · nlinarith only [mul_nonneg D.coe_nonneg (mul_pos hC hb).le]
  · nlinarith only [mul_pos hC hb]

end Glass.New12

#print axioms Glass.New12.train_spec
#print axioms Glass.New12.train_near
#print axioms Glass.New12.train_scales
