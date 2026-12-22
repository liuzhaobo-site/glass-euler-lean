import Next.IntervalPassive
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Glass.New12

def Flight (L x : ℝ) (right : Bool) : Prop :=
  ∃ (n : ℕ) (t X v : ℕ → ℝ),
    StrictMonoOn t (Iic n) ∧ t 0 = 0 ∧ t n = 6 ∧
    X 0 ∈ Icc 0 L ∧ X n = x ∧
    (∀ k < n, X (k+1) = X k + (t (k+1)-t k)*v k) ∧
    (∀ k < n, if right then 3/4 ≤ v k else v k ≤ -(3/4))

theorem Flight.exit {L x : ℝ} {d : Bool} (h : Flight L x d) (hl : L ≤ 4) :
    if d then L < x else x < 0 := by
  obtain ⟨n,t,X,v,ht,h₀,hn,hx,rfl,he,hv⟩ := h
  have hf : DirectFlight 0 (L/2) (X n/2) d := by
    refine ⟨n,fun k => t k * (2/3),fun k => X k/2,fun k => v k * (3/4),
      fun i hi j hj hij => mul_lt_mul_of_pos_right (ht hi hj hij) (by norm_num),
      by simp [h₀],by norm_num [hn],⟨by linarith [hx.1],by linarith [hx.2]⟩,rfl,?_,?_⟩
    · intro k hk
      simp only [he k hk]
      ring
    · intro k hk
      specialize hv k hk
      cases d <;> simp at hv ⊢ <;> linarith
  have ho := hf.outside (by linarith)
  cases d <;> simp at ho ⊢ <;> linarith

theorem window_exit {L x : ℝ} (hL : 0 < L) (h : L ≤ 4) {d : Bool}
    (hf : Flight L x d) : DirectFlight (-1) 1 (windowPosition L x) d := by
  have hx := hf.exit h
  let a : ℝ := if d then -1 else 1
  let y := windowPosition L x
  have ha : a ∈ Set.Icc (-1) 1 := by cases d <;> norm_num [a]
  have hv : if d then 1/2 < (y-a)/4 else (y-a)/4 < -(1/2) := by
    cases d
    · change x < 0 at hx
      change (windowPosition L x - 1)/4 < -(1/2)
      rw [windowPosition,ite_eq_left hx]
      linarith only [div_neg_of_neg_of_pos hx hL]
    · change L < x at hx
      change 1/2 < (windowPosition L x - (-1))/4
      rw [windowPosition,ite_eq_right (hL.trans hx).not_gt]
      have hy : 1 < x/L := (lt_div_iff₀ hL).mpr (by rwa [one_mul])
      linarith only [hy]
  refine ⟨1,(fun k => if k = 0 then 0 else 4),(fun k => if k = 0 then a else y),
    (fun _ => (y-a)/4),?_,rfl,rfl,ha,rfl,?_,fun _ _ => hv⟩
  · intro i _ k hk hik
    have hk' := Set.mem_Iic.mp hk
    have hi : i = 0 := by omega
    have hk₁ : k = 1 := by omega
    rw [hi,hk₁]
    norm_num
  · intro k hk
    have hk₀ : k = 0 := by omega
    rw [hk₀]
    norm_num
    ring

/-- Physical positions and flights are tested on [0,L]. The profiles
and entropy projections in the convergence assumptions use z=x/L. -/
def IntervalTracking (γ L A V : ℝ) (U : Path) (p : State) : Prop :=
  ∃ (W : ℝ) (m : ℝ → ℕ → ℕ) (x : ∀ t n, Fin (m t n) → ℝ)
      (f : ∀ t n, Fin (m t n) → SliceFront) (fresh : ∀ n, Fin (m 6 n) → ℝ),
    let u := fun t y => p2 γ (windowPath L U t y) - p2 γ p
    (∀ t ∈ Icc (0:ℝ) 8, ∀ n,
      (∀ i, (f t n i).Small γ V) ∧
      (∑ i, (((f t n i).deltaState γ).2.1 - ((f t n i).deltaState γ).1)) = 0 ∧
      (∑ i, (|(f t n i).left|+|(f t n i).right|)) ≤ A ∧
      (∑ i, (f t n i).extra) ≤ A*V) ∧
    (∀ n, (∀ i, 0 ≤ fresh n i) ∧ (∑ i, fresh n i) ≤ A*V ∧
      (∀ i, fresh n i < |(f 6 n i).left| → Flight L (x 6 n i) false) ∧
      (∀ i, fresh n i < |(f 6 n i).right| → Flight L (x 6 n i) true)) ∧
    (∀ t ∈ Icc (0:ℝ) 8, Integrable (u t) (dx 1) ∧
      Tendsto (fun n => ∫ y, ‖acousticSlice γ (x t n) (f t n) (L*y) - u t y‖ ∂dx 1)
        atTop (𝓝 0)) ∧
    0 ≤ W ∧ (∀ t ∈ Icc (0:ℝ) 8, EntropyApprox γ A 8 W (windowPath L U 0) (windowPath L U t))


/-- Reindex slice estimates only, leaving the physical PDE unchanged. -/
noncomputable def exchange : ℝ ≃ ℝ := Equiv.swap 4 6
@[simp] theorem exchange_zero : exchange 0 = 0 := by norm_num [exchange,Equiv.swap_apply_def]
@[simp] theorem exchange_four : exchange 4 = 6 := by simp [exchange]
@[simp] theorem exchange_twice (t : ℝ) : exchange (exchange t) = t := by simp [exchange]
theorem exchange_mem {t : ℝ} (h : t ∈ Icc (0:ℝ) 8) : exchange t ∈ Icc (0:ℝ) 8 := by
  unfold exchange
  rw [Equiv.swap_apply_def]
  split_ifs <;> first | exact h | norm_num

theorem IntervalTracking.compress {γ L A V : ℝ} {U : Path} {p : State}
    (h : IntervalTracking γ L A V U p) (hL : 0 < L) (hl : L ≤ 4) :
    PassiveTracking γ A V (windowPath L U ∘ exchange) p := by
  unfold IntervalTracking at h
  rw [← exchange_four] at h
  obtain ⟨W,m,x,f,fresh,hs,hf,ht,hw,hE⟩ := h
  let X := fun t n (i : Fin (m t n)) => windowPosition L (x t n i)
  refine ⟨W,m ∘ exchange,(fun t => X (exchange t)),(fun t => f (exchange t)),fresh,
    fun _ h => hs _ (exchange_mem h),?_,?_,hw,?_⟩
  · intro n
    obtain ⟨hn,hb,h₁,h₂⟩ := hf n
    exact ⟨hn,hb,fun i hi => window_exit hL hl (h₁ i hi),
      fun i hi => window_exit hL hl (h₂ i hi)⟩
  · intro t ht'
    have H := ht (exchange t) (exchange_mem ht')
    refine ⟨H.1,H.2.congr' (Eventually.of_forall fun n => ?_)⟩
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ y ∂dx 1, y ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo]
      with y hy
    simp only [Function.comp_apply, acousticSlice,leftTailSum,X,windowPosition_le hL _ hy.1.le]
  · intro t ht'
    simpa only [Function.comp_apply,exchange_zero] using hE _ (exchange_mem ht')

theorem interval_passive {γ K : ℝ} (hg : 1 < γ) (hK : 1 ≤ K) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ {L : ℝ}, 0 < L → L ≤ 4 → ∀ U : Path,
    let p := reference γ
    let V := initialSize p (windowPath L U 0)
    let A := initialSize (soundPair γ p) (soundPair γ ∘ windowPath L U 0)
    let u := fun t y => p2 γ (U t y) - p2 γ p
    Near L p ε (U 0) → IntervalTracking γ L (K*A) (K*V) U p →
    ENNReal.ofReal V = eLpNorm (fun y => U 0 y - p) ∞ (dx L) + tv L (U 0) ∧
    ENNReal.ofReal A = eLpNorm (u 0) ∞ (dx L) + tv2 L (u 0) ∧
    (∀ t ∈ Icc (0:ℝ) 8, eLpNorm (u t) ∞ (dx L) + tv2 L (u t) ≤ ENNReal.ofReal (D*A)) ∧
    (∀ t ∈ Icc (0:ℝ) 8, ∃ g : ℝ → ℝ,
      (fun y => entropy γ (U t y) - entropy γ (U 0 y)) =ᵐ[dx L] g ∧
      (⨆ y ∈ Ioo (0:ℝ) L, ENNReal.ofReal |g y|) + eVariationOn g (Ioo 0 L) ≤
        ENNReal.ofReal (D*A^3)) ∧
    eLpNorm (u 6) ∞ (dx L) + tv2 L (u 6) ≤ ENNReal.ofReal (D*A*V) := by
  obtain ⟨ε,D,hε,hD,H⟩ := normalized_passive hg hK
  refine ⟨ε,D,hε,hD,?_⟩
  intro L hL hl U p V A u h₀ h
  have hw : Near 1 p ε ((windowPath L U ∘ exchange) 0) := by
    simpa only [Function.comp_apply,exchange_zero] using window_near hL h₀
  have H₀ := H _ hw
  simp only [Function.comp_apply,exchange_zero] at H₀
  have HH := H₀ (h.compress hL hl)
  simp only [exchange_four] at HH
  obtain ⟨ev,ea,h₁,h₂,h₃⟩ := HH
  refine ⟨ev.trans (window_state hL p U),ea.trans (window_pair hL γ p U 0),
    fun t ht => (window_pair hL γ p U t).symm.trans_le (by simpa only [exchange_twice] using h₁ _ (exchange_mem ht)),?_,
    (window_pair hL γ p U 6).symm.trans_le h₃⟩
  intro t ht
  have HH₂ := h₂ _ (exchange_mem ht)
  simp only [exchange_twice] at HH₂
  obtain ⟨g,he,hb⟩ := HH₂
  obtain ⟨he',hb'⟩ := scalar_dilation hL he hb
  refine ⟨fun x => g (x/L),?_,hb'⟩
  filter_upwards [he'] with y hy
  change entropy γ (U t (L*(y/L))) - entropy γ (U 0 (L*(y/L))) = g (y/L) at hy
  rwa [mul_div_cancel₀ _ hL.ne'] at hy

end Glass.New12


