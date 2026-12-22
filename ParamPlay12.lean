import Stitch12
import Launch12

/-! Joint trials for §6. The amplitudes, every offset of both
orientations and the input profile can vary on the same space.
The offset map is evaluated before imposing the fixed point. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped ENNReal Topology
namespace Glass.Relay12
open New12 New12.Trains Launch12

variable {A : Type*} [TopologicalSpace A] {γ Z C c b D K r : ℝ} {j n : ℕ}

def ContinuousL1 (f : A → Profile) : Prop :=
  ∀ a (δ : ℝ), 0 < δ → ∀ᶠ u in 𝓝 a, l1 1 (f a) (f u) ≤ δ

theorem ContinuousL1.flip {f : A → Profile} (h : ContinuousL1 f) :
    ContinuousL1 (fun a => reverse (f a)) := by
  simpa only [ContinuousL1,Stitch12.flip_l1] using h

def ParamLaunch (A : Type*) [TopologicalSpace A] (γ Z C c b : ℝ) (n : ℕ) :=
  ∀ (w : A → Fin n → ℝ) (z : A → ↥(offsets n)) (f : A → Profile),
    Continuous w → Continuous z → ContinuousL1 f →
    (∀ a i, 0 ≤ w a i) → (∀ a, (∑ i, w a i) ≤ √c*b) →
    (∀ a, Near 1 (reference γ) (c*b) (f a)) →
    ∃ (d : A → TrainData n c b) (U : A → Path) (v : A → ↥(offsets n)),
      Continuous v ∧ ContinuousL1 (fun a x => U a 6 (x+3)) ∧
      ∀ a, (d a).w = w a ∧ (d a).z = (z a).val ∧
        Leg γ Z (d a) (f a) (fun x => U a 6 (x+3)) (U a) ∧
        (v a = z a → Records γ C c b (d a).w
          (sal γ (fun x => U a 6 (x+3)) - sal γ (f a)))

/-- The two offset vectors for each of the j pairs. -/
def blocks (n j : ℕ) : Set (Fin j → (Fin n → ℝ) × (Fin n → ℝ)) :=
  Set.pi univ (fun _ => offsets n ×ˢ offsets n)

theorem blocks_geometry (n j : ℕ) :
    IsCompact (blocks n j) ∧ Convex ℝ (blocks n j) ∧ (blocks n j).Nonempty := by
  obtain ⟨hk,hv,z,hz⟩ := offsets_geometry n
  exact ⟨isCompact_univ_pi fun _ => hk.prod hk,
    convex_pi fun _ _ => hv.prod hv,fun _ => (z,z),fun _ _ => ⟨hz,hz⟩⟩

def positive (x : ↥(blocks n j)) (i : Fin j) : ↥(offsets n) :=
  ⟨(x.val i).1,(x.property i (mem_univ _)).1⟩

def negative (x : ↥(blocks n j)) (i : Fin j) : ↥(offsets n) :=
  ⟨(x.val i).2,(x.property i (mem_univ _)).2⟩

private theorem along {X : Type*} {g : X} {Good : ℕ → X → Prop}
    {Step : Fin j → X → X → Prop}
    (h : Good 0 g) (step : ∀ (i : Fin j) y, Good i.val y → ∃ z, Good (i.val+1) z ∧ Step i y z) :
    ∃ F : ℕ → X, F 0 = g ∧ (∀ k ≤ j, Good k (F k)) ∧
      ∀ i, Step i (F i.val) (F (i.val+1)) := by
  have go (k : ℕ) (hk : k ≤ j) : ∃ F : ℕ → X, F 0 = g ∧ (∀ u ≤ k, Good u (F u)) ∧
      ∀ i : Fin j, i.val < k → Step i (F i.val) (F (i.val+1)) := by
    induction k with
    | zero => exact ⟨fun _ => g,rfl,fun u hu => by simpa only [show u = 0 by omega] using h,
        fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨F,h₀,hs,ht⟩ := ih (by omega)
      obtain ⟨z,hz,he⟩ := step ⟨k,hk⟩ _ (hs k le_rfl)
      refine ⟨Function.update F (k+1) z,by simp [h₀],?_,?_⟩
      · intro u hu
        rcases hu.eq_or_lt with h|h
        · subst u; simpa using hz
        rw [Function.update_of_ne h.ne]
        exact hs u (by omega)
      intro i hi
      rw [Function.update_of_ne hi.ne]
      by_cases e : i.val = k
      · obtain rfl : i = ⟨k,hk⟩ := Fin.ext e
        simpa using he
      rw [Function.update_of_ne (by omega : i.val+1 ≠ k+1)]
      exact ht i (by omega)
  obtain ⟨F,h₀,hs,ht⟩ := go j le_rfl
  exact ⟨F,h₀,hs,fun i => ht i i.isLt⟩

def PairUpdate (γ Z C c b K r : ℝ) (u : A → Strengths n) (x : A → ↥(blocks n j))
    (i : Fin j) (g h : A → Profile) :=
  ∃ (L R : A → TrainData n c b) (M : A → Profile) (U W : A → Path)
    (v w : A → ↥(offsets n)), Continuous v ∧ Continuous w ∧
    ∀ a, (L a).w = left (u a) ∧ (R a).w = right (u a) ∧
      (L a).z = (positive (x a) i).val ∧ (R a).z = (negative (x a) i).val ∧
      Leg γ Z (L a) (g a) (M a) (U a) ∧
      Leg γ Z (R a) (reverse (M a)) (reverse (h a)) (W a) ∧
      Check γ K Z c b r j (2*i.val+1) (M a) ∧
      (v a = positive (x a) i → Records γ C c b (L a).w
        (sal γ (fun y => U a 6 (y+3)) - sal γ (g a))) ∧
      (w a = negative (x a) i → Records γ C c b (R a).w
        (sal γ (fun y => W a 6 (y+3)) - sal γ (reverse (M a))))

def PairCheck (γ K Z c b r : ℝ) (j k : ℕ) (g : A → Profile) :=
  ContinuousL1 g ∧ ∀ a, Check γ K Z c b r j (2*k) (g a)

theorem pair_update {u : A → Strengths n} {x : A → ↥(blocks n j)}
    (hZ : 0 < Z) (hb : 0 < b) (hc : 0 < c) (hK : 0 < K) (hD : 1 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 1) (hrb : r ≤ c*b)
    (recov : Reconstruct γ D) (hcap : D*(4*(Z*b^2)+Cap K Z c b j (2*j)) ≤ r)
    (hu : Continuous u) (hx : Continuous x) (ha : ∀ a, ‖u a‖ ≤ √c*b)
    (go : ParamLaunch A γ Z C c b n)
    (i : Fin j) (g : A → Profile) (h : PairCheck γ K Z c b r j i.val g) :
    ∃ z, PairCheck γ K Z c b r j (i.val+1) z ∧ PairUpdate γ Z C c b K r u x i g z := by
  have hleft (a : A) (l : Fin n) : 0 ≤ left (u a) l := le_max_right _ _
  have hright (a : A) (l : Fin n) : 0 ≤ right (u a) l := le_max_right _ _
  have hsum (a) := (split_mass (u a)).trans_le (ha a)
  have hl (a) := (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hright a i))).trans (hsum a)
  have hrr (a) := (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hleft a i))).trans (hsum a)
  have hxy := (continuous_apply i).comp (continuous_subtype_val.comp hx)
  have hlc : Continuous (fun a => left (u a)) := by
    unfold left
    fun_prop
  have hrc : Continuous (fun a => right (u a)) := by
    unfold right
    fun_prop
  obtain ⟨L,U,v,hv,hM,hL⟩ := go _ (fun a => positive (x a) i) g hlc
    (hxy.fst.subtype_mk _) h.1 hleft hl
    (fun a => ⟨(h.2 a).norm.1,(h.2 a).norm.2.trans (ENNReal.ofReal_le_ofReal hrb)⟩)
  let M : A → Profile := fun a y => U a 6 (y+3)
  have hy a := (h.2 a).advance (hL a).2.2.1 (by omega) hZ hb hc hK hD hr' recov hcap
  have hm a := (hy a).flip hr hZ hb
  obtain ⟨R,W,w,hw,hN,hR⟩ := go _ (fun a => negative (x a) i) (fun a => reverse (M a)) hrc
    (hxy.snd.subtype_mk _) hM.flip hright hrr
    (fun a => ⟨(hm a).norm.1,(hm a).norm.2.trans (ENNReal.ofReal_le_ofReal hrb)⟩)
  refine ⟨_,⟨hN.flip,?_⟩,L,R,M,U,W,v,w,hv,hw,?_⟩
  · intro a
    rw [show 2*(i.val+1) = 2*i.val+1+1 by omega]
    exact ((hm a).advance (hR a).2.2.1 (by omega) hZ hb hc hK hD hr' recov hcap).flip hr hZ hb
  intro a
  exact ⟨(hL a).1,(hR a).1,(hL a).2.1,(hR a).2.1,(hL a).2.2.1,
    by rw [twice]; exact (hR a).2.2.1,hy a,(hL a).2.2.2,(hR a).2.2.2⟩

/-- Every point of the joint domain produces an actual run. When
the proposed offsets coincide with the update, the run is recorded. -/
def ParamRun (γ K Z C c b r : ℝ) (u : A → Strengths n) (x y : A → ↥(blocks n j))
    (f g : A → Profile) :=
  ∀ a, ∃ (L R : Fin j → TrainData n c b), ∃ F M U W, F 0 = f a ∧ F j = g a ∧
    (∀ i, (L i).w = left (u a)) ∧ (∀ i, (R i).w = right (u a)) ∧
    (∀ i, (L i).z = (positive (x a) i).val) ∧ (∀ i, (R i).z = (negative (x a) i).val) ∧
    Run γ K Z r L R F M U W ∧ (y a = x a → Recorded γ C L R F M U W)

theorem param_play {u : A → Strengths n} {x : A → ↥(blocks n j)} {f : A → Profile}
    (hZ : 0 < Z) (hb : 0 < b) (hc : 0 < c) (hK : 0 < K) (hD : 1 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 1) (hrb : r ≤ c*b)
    (recov : Reconstruct γ D) (hcap : D*(4*(Z*b^2)+Cap K Z c b j (2*j)) ≤ r)
    (hu : Continuous u) (hx : Continuous x) (ha : ∀ a, ‖u a‖ ≤ √c*b)
    (go : ParamLaunch A γ Z C c b n)
    (init : PairCheck γ K Z c b r j 0 f) :
    ∃ (y : A → ↥(blocks n j)) (g : A → Profile), Continuous y ∧ ContinuousL1 g ∧
      ParamRun γ K Z C c b r u x y f g := by
  obtain ⟨F,h₀,hF,hstep⟩ := along init
    (pair_update hZ hb hc hK hD hr hr' hrb recov hcap hu hx ha go)
  unfold PairUpdate at hstep
  choose L R M U W v w hv hw he using hstep
  let y : A → ↥(blocks n j) := fun a =>
    ⟨fun i => ((v i a).val,(w i a).val),fun i _ => ⟨(v i a).property,(w i a).property⟩⟩
  refine ⟨y,F j,?_,(hF j le_rfl).1,?_⟩
  · exact (continuous_pi fun i => (continuous_subtype_val.comp (hv i)).prodMk
      (continuous_subtype_val.comp (hw i))).subtype_mk _
  intro a
  refine ⟨fun i => L i a,fun i => R i a,fun k => F k a,fun i => M i a,
    fun i => U i a,fun i => W i a,congrFun h₀ a,rfl,fun i => (he i a).1,
    fun i => (he i a).2.1,fun i => (he i a).2.2.1,fun i => (he i a).2.2.2.1,
    ⟨fun i => (he i a).2.2.2.2.1,fun i => (he i a).2.2.2.2.2.1,
      fun k hk => (hF k hk).2 a,fun i => (he i a).2.2.2.2.2.2.1⟩,?_⟩
  intro hfix
  have eq (i : Fin j) := congrFun (congrArg Subtype.val hfix) i
  exact ⟨fun i => (he i a).2.2.2.2.2.2.2.1 (Subtype.ext (congrArg Prod.fst (eq i))),
    fun i => (he i a).2.2.2.2.2.2.2.2 (Subtype.ext (congrArg Prod.snd (eq i)))⟩

theorem param_trains (hg : 1 < γ) {G : ℝ}
    (hG : 1 ≤ G) (hZ : 0 < Z) :
    ∃ s K : ℝ, 0 < s ∧ s ≤ 1 ∧ 1 ≤ K ∧
    ∀ {A : Type*} [TopologicalSpace A] {n j : ℕ} {C b c : ℝ} {f : Profile} (u : A → Strengths n) (x : A → ↥(blocks n j)),
      0 < j → 0 < c → c ≤ 1 → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f → Continuous u → Continuous x →
      (∀ a, ‖u a‖ ≤ √c*b) → ParamLaunch A γ Z C c b n →
      ∃ (y : A → ↥(blocks n j)) (g : A → Profile), Continuous y ∧ ContinuousL1 g ∧
        ParamRun γ K Z C c b (c*b/G^5) u x y (fun _ => f) g := by
  have hp : Physical γ (reference γ) :=
    physical_conserved hg (w := triple γ 0 1) ⟨one_pos.trans hg,one_pos⟩
  obtain ⟨ξ,K₀,hξ,hK₀,hq⟩ := initial_coordinates hg hp
  let K := K₀+1
  have hK : 1 ≤ K := le_add_of_nonneg_left hK₀.le
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨D,hD,recov⟩ := recover hg
  have hD' := zero_lt_one.trans_le hD
  have hG' := zero_lt_one.trans_le hG
  let s := min 1 (min ξ (1/(G^5*(D*(4*Z+K+2*Z)))))
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s,K,hs,min_le_left _ _,hK,?_⟩
  intro A inst n j C b c f u x hj hc hc' hb hb' hj' hf hu hx ha go
  have hbs := hb'.trans (mul_le_of_le_one_right hs.le hc')
  obtain ⟨h₁,h₂,_⟩ : b ≤ 1 ∧ b ≤ ξ ∧ b ≤ 1/(G^5*(D*(4*Z+K+2*Z))) := by
    simpa only [s,le_min_iff] using hbs
  have hcut : s ≤ 1/(G^5*(D*(4*Z+K+2*Z))) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hr,hr',hi,hcap⟩ := scales hG hD hK hZ hcut hb hc hc' hb' hj'
  have hpos : 0 < c*j*b^3 := by positivity
  obtain ⟨z,he,_,_,_,_,hscalar⟩ := hq hpos (hi.trans (hr'.trans h₂)) hf
  have hle : K₀*(c*j*b^3) ≤ Cap K Z c b j 0 := by
    simp only [Cap,Nat.cast_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos.le
  have hsal : Sal γ (Cap K Z c b j 0) f :=
    ⟨sal γ z,he.mono (fun _ e => congrArg (entropy γ) e),
      fun x hx => (hscalar.1 x hx).trans hle,
      hscalar.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
  refine param_play hZ hb hc hK' hD hr (hr'.trans h₁)
    (div_le_self (by positivity) (one_le_pow₀ hG)) recov hcap hu hx ha go ⟨?_,?_⟩
  · intro a δ hδ
    exact Eventually.of_forall fun _ => by simpa [l1] using hδ.le
  exact fun _ => ⟨hsal,⟨hf.1,hf.2.trans (ENNReal.ofReal_le_ofReal hi)⟩,fun h => (lt_irrefl _ h).elim⟩

end Glass.Relay12

