import SweptTrace12
import Stitch12

/-! The last transfer retains the identity of the approximating runs.
The selected graph profile is therefore a trace for the Green formula
after arbitrary concatenation with the preceding admissible path. -/
noncomputable section
open Set MeasureTheory Filter Metric Real
open scoped Topology ENNReal
namespace Glass.Green12
open New12 New12.Trains Evolution12 FinishStrip12
variable {γ b A V S δ B M D H J R c : ℝ} {K : Trains.Box} {m k : ℕ}
    {f : Profile} {F : ℕ → Path} {U : Path}

def Realized (γ b S H : ℝ) (K : Trains.Box) (U : Path) : Prop :=
  ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (δ C M B : ℝ) (m : ℕ) (r : Run G ι γ 1 δ C S K m),
      r.total ≤ H ∧ r.Fast b ∧ G.Evolves γ δ M B S K (reference γ) U

def Retained (γ b : ℝ) (U : Path) (f : Profile) : Prop :=
  ∀ {a : ℝ} {W : Path}, Stitch12.Along W a 8 U →
    TimeLip 1 (a+8) W → Captured γ b a W f

theorem realize {e : ℝ} (k : ℕ) (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1) (hS : 0 ≤ S)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ b/64) (hv : V ≤ b/64) (hD : WaveConstant γ D K)
    (h : Resolved γ 1 δ M S A V D K m f e) :
    ∃ (u : Path) (B : ℝ), 0 ≤ B ∧ B ≤ (1/2:ℝ)^(m+1)*M ∧
      History γ b A V S M δ B K (reference γ) k u ∧ Realized γ b S M K u ∧ l1 1 (u 0) f ≤ e := by
  obtain ⟨G,α,fi,de,C,r,hend,hr,he⟩ := h
  obtain ⟨U,h₀,hu⟩ := r.evolves hend hg hδ₀ hr.1 le_rfl
  have ht := r.total_nonneg
  refine ⟨U,r.aux,by unfold Run.aux; positivity,
    mul_le_mul_of_nonneg_left hr.1 (by positivity),
    ⟨⟨G,α,fi,de,r.tr.L,r.tr.R,r.tr.order,r.w,C,hu,r.labels hD hr⟩,?_⟩,
    ⟨G,α,fi,de,δ,C,M,r.aux,m,r,hr.1,Run.fast hg hb hb' hδ hv hD hr,hu⟩,
    by rw [h₀]; exact he⟩
  intro _
  exact (Run.Slant.history hg hb hb' hS hδ hv hD hr hu).2 rfl

def Prepared (γ b J H : ℝ) (K : Trains.Box) (k : ℕ) (f : Profile) : Prop :=
  ∃ (S M : ℝ) (δ B : ℕ → ℝ) (F : ℕ → Path),
    0 ≤ S ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0) ∧
    (∀ n, 0 ≤ B n) ∧ (∀ n, M+B n ≤ H) ∧
    (∀ n, History γ b (J*amp γ f) (J*Trains.size γ f) S M (δ n) (B n) K
      (reference γ) k (F n)) ∧ (∀ n, Realized γ b S M K (F n)) ∧
      Tendsto (fun n => l1 1 (F n 0) f) atTop (𝓝 0)

theorem prepared {ρ : ℝ} (k : ℕ)
    (hg : 1 < γ) (hb : 0 < b) (hb' : b ≤ 1) (hS : 0 ≤ S)
    (hv : J*Trains.size γ f ≤ b/64) (hD : WaveConstant γ D K)
    (h : Run.Slant.Approx γ S J R D ρ K f) : Prepared γ b J (R*ρ) K k f := by
  obtain ⟨M,δ,e,hM,hm,hδ,ht,he,hh⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (show 0 < b/64 by positivity)))
  let n : ℕ → ℕ := fun i => i+N
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  choose F B hB hB' hF hr hinit using fun i => realize k hg hb hb' hS (hδ (n i))
    (hN _ (Nat.le_add_left N i)).le hv hD (hh (n i))
  have hlim : Tendsto (fun i : ℕ => (1/2:ℝ)^(i+1)*M) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    simpa only [pow_succ,zero_mul] using (hp.mul_const (1/2:ℝ)).mul_const M
  refine ⟨S,M,δ ∘ n,B,F,hS,ht.comp hn,squeeze_zero hB hB' (hlim.comp hn),hB,
    ?_,hF,hr,squeeze_zero (fun i => l1_nonneg _ _ _) hinit (he.comp hn)⟩
  intro i
  have h₁ : B i ≤ M := (hB' i).trans
    (mul_le_of_le_one_left hM (pow_le_one₀ (by norm_num) (by norm_num)))
  linarith


/-- The graph subsequence from the earlier marked limit has the correct
trace even though its spacetime representative was modified. Restrict to
the same subsequence and use horizontal compactness once more. -/
theorem retained_limit (hg : 1 < γ) (hk : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {b A V S M H : ℝ} {k : ℕ} {F : ℕ → Path}
      {δ B : ℕ → ℝ} {f : Profile},
      0 < b → 0 < H → 0 ≤ S → closedBall (reference γ) (D*H) ⊆ {u | Physical γ u} →
      Tendsto δ atTop (𝓝 0) → Tendsto B atTop (𝓝 0) →
      (∀ n, 0 ≤ B n) → (∀ n, M + B n ≤ H) →
      (∀ n, History γ b A V S M (δ n) (B n) K (reference γ) k (F n)) →
      (∀ n, Realized γ b S M K (F n)) →
      Integrable f (dx 1) → Tendsto (fun n => l1 1 (F n 0) f) atTop (𝓝 0) →
      ∃ U : Path, U 0 = f ∧ Budget 1 8 (reference γ) (D*H) U ∧ TimeLip 1 8 U ∧ Admissible γ 1 8 U ∧
        Near 1 (reference γ) (D*H) (slices γ b k U 6) ∧
        New12.IntervalTracking γ 1 A V (slices γ b k U) (reference γ) ∧
        (k = 4 → Retained γ b U (slices γ b k U 6)) := by
  obtain ⟨E,hE,he⟩ := history_limit hg hk
  obtain ⟨C,hC,hc⟩ := anchored_compact hg hk
  let D := max E (2*C)
  refine ⟨D,hE.trans_le (le_max_left _ _),?_⟩
  intro b A V S M H k F δ B f hb hH hS hphys hδ hB hnn hM hh hr hi hinit
  have h₁ : E*H ≤ D*H := mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le
  have h₂ : 2*(C*H) ≤ D*H := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le
  obtain ⟨U,h₀,hU,hl,ha,hv,htrack,l,hl',hconv⟩ :=
    he hH hS ((closedBall_subset_closedBall h₁).trans hphys) hδ hB hnn hM hh hi hinit
  refine ⟨U,h₀,budget_mono hU h₁,hl,ha,
    ⟨hv.1,hv.2.trans (ENNReal.ofReal_le_ofReal h₁)⟩,htrack,?_⟩
  rintro rfl a W hW hw
  have h₈ : (0:ℝ) < 8 := by norm_num
  obtain ⟨Z,q,hq,hZ,_,_,_,hz⟩ := hc (V := F ∘ l) zero_lt_one h₈ hH hS
    ((closedBall_subset_closedBall h₂).trans hphys) (hδ.comp hl') (hB.comp hl')
    (fun i => hM _) (fun i => ((hh _).horizontal hg).1)
  let Y := fun n => F (l (q n))
  have hy (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8) : Integrable (Y n t) (dx 1) := by
    obtain ⟨G,ι,fi,de,d,c,m,b,k,r,_,_,h⟩ := hr (l (q n))
    obtain ⟨i,hi,ht'⟩ := h.cover t ht
    obtain ⟨hm,heq⟩ := (h.2.2.2.2 i hi).1 t ht'
    unfold Y
    rw [heq]
    exact (slab_near hm).1
  have hshift (t : ℝ) (ht : t ∈ Ioo (6:ℝ) 8) : SliceEq 1 (U t) (Z t) := by
    have ht' : t ∈ Icc (0:ℝ) 8 := ⟨by linarith [ht.1],ht.2.le⟩
    have hu : Tendsto (fun n => l1 1 (Y n t) (U t)) atTop (𝓝 0) := by
      have hslice (X : Path) : slices γ b 4 X t = X t := by
        funext x
        simp [slices,ht.1.ne']
      simpa only [Y,hslice,Function.comp_def] using (hconv t ht').comp hq.tendsto_atTop
    have hz' : Tendsto (fun n => l1 1 (Y n t) (Z t)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hz ε hε] with n hn
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (l1_nonneg _ _ _)]
      exact hn t ht'
    have hzi := (hZ.1 t ht').1
    have hui := (hU.1 t ht').1
    have hzero : Tendsto (fun _ : ℕ => l1 1 (Z t) (Z t)) atTop (𝓝 0) := by simp [l1]
    exact l1_zero_eq hui hzi (tendsto_nhds_unique
      (l1_tendsto (F := fun n => Y n t) (G := fun _ => Z t) (fun n => hy n t ht')
        (fun _ => hzi) hui hzi hu hzero) hz')


  have eq (P : Path) : slices γ b 4 P 6 = graph 6 (d γ b) P := by
    funext x
    simp [slices,graph,d,line,div_eq_mul_inv,mul_comm]
  have hgraph (n : ℕ) : Integrable (graph 6 (d γ b) (Y n)) (dx 1) := by
    obtain ⟨z,hs⟩ := (hh (l (q n))).2 rfl
    have hze : graph 6 (d γ b) (Y n) = slopeTrace γ b (Y n) := by
      rw [← eq]
      funext x
      simp [slices,slopeTrace]
    rw [hze]
    exact (slab_near hs.ordered).1.congr (EventuallyEq.symm hs.crossing)
  refine from_runs (W := Y) (H := M) hg hb hk hS (fun n => hr (l (q n)))
    (fun n t ht => hy n t (Ioo_subset_Icc_self ht)) (fun t ht => hw.1 t (Ioo_subset_Icc_self ht))
    hgraph hv.1 ?_ ?_
  · intro ε hε
    filter_upwards [hz ε hε] with n hn
    intro t ht
    rw [hW t ⟨by linarith [ht.1],ht.2.le⟩,l1_of_eq EventuallyEq.rfl (hshift t ht)]
    exact hn _ ⟨by linarith [ht.1],ht.2.le⟩
  · have h := (hconv 6 (by norm_num)).comp hq.tendsto_atTop
    simpa only [Function.comp_def,eq,Y] using h

private theorem widen {p : State} {r r' : ℝ} (h : Near 1 p r f) (hr : r ≤ r') :
    Near 1 p r' f := ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal hr)⟩

theorem traced_restart {R : ℝ} (hg : 1 < γ) (hk : IsCompact K) (hR : 0 < R) :
    ∃ G ε : ℝ, 1 ≤ G ∧ 0 < ε ∧
    ∀ {b c J r : ℝ} {f : Profile},
      0 < b → 0 < r → G^5*r ≤ c*b → c*b ≤ ε →
      Near 1 (reference γ) r f →
      (∀ k < 5, ∀ g : Profile, Near 1 (reference γ) (G^k*r) g →
        Prepared γ b J (R*(G^k*r)) K k g) →
      ∃ (F : ℕ → Profile) (U : ℕ → Path), F 0 = f ∧
        Restarted γ J c b F U ∧ (∀ k ≤ 5, Near 1 (reference γ) (G^k*r) (F k)) ∧
          Retained γ b (U 4) (F 5) := by
  classical
  obtain ⟨D,hD,H⟩ := retained_limit hg hk
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨η,hη,hphys⟩ := nhds_basis_closedBall.mem_iff.mp ((physical_open hg).mem_nhds hp)
  obtain ⟨ε,E,hε,_,hi⟩ := initial hg hp
  let G := max 1 (D*R)
  have hG : 1 ≤ G := le_max_left _ _
  have hG' : 0 < G := zero_lt_one.trans_le hG
  refine ⟨G,min η ε,hG,lt_min hη hε,?_⟩
  intro b c J r f hb₀ hr hcut hsmall hf hready
  let p := reference γ
  let rad (k : ℕ) := G^k*r
  have hr₀ (k : ℕ) : 0 < rad k := by unfold rad; positivity
  have hr₅ (k : ℕ) (h : k ≤ 5) : rad k ≤ c*b :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG h) hr.le).trans hcut
  have hs (k : ℕ) (g : Profile) : ∃ X : Path, k < 5 → Near 1 p (rad k) g →
      X 0 = g ∧ Near 1 p (rad (k+1)) (slices γ b k X 6) ∧
      Admissible γ 1 8 X ∧ TimeLip 1 8 X ∧ Budget 1 8 p (c*b) X ∧
      New12.IntervalTracking γ 1 (J*amp γ g) (J*size γ g) (slices γ b k X) p ∧
      (k = 4 → Retained γ b X (slices γ b k X 6)) := by
    by_cases ht : k < 5 ∧ Near 1 p (rad k) g
    · obtain ⟨W,M,δ,B,Y,hW,hδ,hB,hn,hb,hh,hy,ht'⟩ := hready k ht.1 g ht.2
      have h₁ : D*(R*rad k) ≤ rad (k+1) := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (D*R)) (hr₀ k).le).trans_eq
          (by unfold rad G; rw [pow_succ]; ring)
      have h₂ := h₁.trans (hr₅ (k+1) ht.1)
      have h₃ : closedBall p (D*(R*rad k)) ⊆ {u | Physical γ u} :=
        (closedBall_subset_closedBall (h₂.trans (hsmall.trans (min_le_left _ _)))).trans hphys
      obtain ⟨X,h₀,hu,hl,ha,hv,htt,hret⟩ := H hb₀ (mul_pos hR (hr₀ k)) hW h₃ hδ hB hn hb hh hy
        ht.2.1 ht'
      exact ⟨X,fun _ _ => ⟨h₀,widen hv h₁,ha,hl,budget_mono hu h₂,htt,hret⟩⟩
    exact ⟨fun _ => g,fun h₁ h₂ => False.elim (ht ⟨h₁,h₂⟩)⟩
  choose X hx using hs
  let F : ℕ → Profile := Nat.rec f (fun k g => slices γ b k (X k g) 6)
  let U : ℕ → Path := fun k => X k (F k)
  have hgood (k : ℕ) (h : k ≤ 5) : Near 1 p (rad k) (F k) := by
    induction k with
    | zero => simpa [rad,F] using hf
    | succ k ih => exact (hx k (F k) h (ih (by omega))).2.1
  have ht (k : ℕ) (h : k < 5) := hx k (F k) h (hgood k h.le)
  have hint (k : ℕ) (h : k ≤ 5) : IntegrableOn (sal γ (F k)) (Ioo 0 1) := by
    obtain ⟨z,he,hv⟩ := hi (hr₀ k) ((hr₅ k h).trans (hsmall.trans (min_le_right _ _))) (hgood k h)
    have hz : Integrable z (dx 1) :=
      bv_unit_integrable (hv.trans_lt ENNReal.ofReal_lt_top).ne
    exact hz.congr he.symm
  have hc : Chain γ J c b F U :=
    ⟨hint,fun k h => widen (hgood k h.le) (hr₅ k h.le),fun k h => (ht k h).1,
      fun _ _ => EventuallyEq.rfl,fun k h => (ht k h).2.2.2.2.2.1⟩
  exact ⟨F,U,rfl,⟨hc,fun _ _ => rfl,fun k h => (ht k h).2.2.1,fun k h => (ht k h).2.2.2.1,
    fun k h => (ht k h).2.2.2.2.1,widen (hgood 5 le_rfl) (hr₅ 5 le_rfl)⟩,hgood,
      (ht 4 (by decide)).2.2.2.2.2.2 rfl⟩




theorem traced_launch {J R : ℝ} (hg : 1 < γ) (hk : IsCompact K) (hS : 0 ≤ S)
    (hJ : 0 ≤ J) (hR : 0 < R) (hD : WaveConstant γ D K) :
    ∃ G ε : ℝ, 1 ≤ G ∧ 0 < ε ∧ ∀ {b c r : ℝ} {f : Profile},
    0 < b → b ≤ 1 → 0 < r → G^5*r ≤ c*b → c*b ≤ ε → J*c ≤ 1/64 →
    Near 1 (reference γ) r f →
    (∀ k < 5, ∀ g : Profile, Near 1 (reference γ) (G^k*r) g →
      Run.Slant.Approx γ S J R D (G^k*r) K g) →
    ∃ (F : ℕ → Profile) (U : ℕ → Path), F 0 = f ∧
      Trains.Restarted γ J c b F U ∧ (∀ k ≤ 5, Near 1 (reference γ) (G^k*r) (F k)) ∧
        Retained γ b (U 4) (F 5) := by
  obtain ⟨G,ε,hG,hε,H⟩ := traced_restart hg hk hR
  refine ⟨G,ε,hG,hε,?_⟩
  intro b c r f hb hb' hr h₁ h₂ h₃ hf h
  apply H hb hr h₁ h₂ hf
  intro k hk' g h₀
  have hG' := zero_lt_one.trans_le hG
  have hs : Trains.size γ g ≤ G^k*r := (exact_initial_size (by positivity) h₀).2.1
  have ht : G^k*r ≤ c*b :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG hk'.le) hr.le).trans h₁
  refine prepared k hg hb hb' hS ?_ hD (h k hk' g h₀)
  exact (mul_le_mul_of_nonneg_left (hs.trans ht) hJ).trans
    (by linarith only [mul_le_mul_of_nonneg_right h₃ hb.le])



open Initial12 Interaction12 StartRow12
private theorem neighborhood (hg : 1 < γ) :
    ∃ (K : Set Point) (D ε : ℝ), IsCompact K ∧ Box γ D ε K := by
  let K := Metric.closedBall (Initial12.base γ) 1
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨D,ε,H⟩ := box hg hk
    (mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) Metric.ball_subset_closedBall)
  exact ⟨K,D,ε,hk,H⟩

/-- The margin on the last passage follows from J*c ≤ 1/64 and the
eventual smallness of the mesh. -/
theorem traced_five (hg : 1 < γ) :
    ∃ J G η : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 0 < η ∧
    ∀ {b c r : ℝ} {f : Profile}, 0 < b → b ≤ 1 → 0 < r → G^5*r ≤ c*b → c ≤ η →
    Near 1 (reference γ) r f →
    ∃ (F : ℕ → Profile) (U : ℕ → Path), F 0 = f ∧
      Trains.Restarted γ J c b F U ∧ (∀ k ≤ 5, Near 1 (reference γ) (G^k*r) (F k)) ∧
        Retained γ b (U 4) (F 5) := by
  obtain ⟨K,D,ε,hk,H⟩ := neighborhood hg
  obtain ⟨a,J,R,ha,hJ,hR,hinit⟩ := Unit12.approx H hk
  have hJ' := zero_lt_one.trans_le hJ
  obtain ⟨G,z,hG,hz,h⟩ := traced_launch hg hk zero_le_two hJ'.le hR H.lip
  refine ⟨J,G,min a (min z ((1/64)/J)),hJ,hG,by positivity,?_⟩
  intro b c r f hb hb' hr hcut hc hf
  have hG' := zero_lt_one.trans_le hG
  have hcb := (show 0 < G^5*r by positivity).trans_le hcut
  have hc' : 0 < c := pos_of_mul_pos_left hcb hb.le
  have hbc := mul_le_of_le_one_right hc'.le hb'
  obtain ⟨h₁,h₂,h₃⟩ : c ≤ a ∧ c ≤ z ∧ c ≤ (1/64)/J := by
    simpa only [le_min_iff] using hc
  refine h hb hb' hr hcut (hbc.trans h₂) ((le_div_iff₀' hJ').mp h₃) hf ?_
  intro k hk' g hnear
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG hk'.le) hr.le
  exact hinit (by positivity) (hu.trans (hcut.trans (hbc.trans h₁))) hnear



end Glass.Green12
