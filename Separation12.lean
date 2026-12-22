import Reverse12
import Paper.Sections.OrdinaryLocal

/-! §8.2, (8.8) in elapsed time from launch or separation.
We retain the exact factor 1-12V against every previous observation.
This also links the actual edge velocity law to the minimizer in (9.2). -/
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Glass.Reverse12

variable {ι κ : Type} [Fintype ι] [Fintype κ] {i j k₂ : SpeedBand}
  {γ V H r σ : ℝ} {Y W : ℝ → ℝ}

/-- A pair of facing edges in elapsed time. For ordinary labels the
edge is the centre. In particular no speed is required before launch.
The instantaneous law includes spatial reconstruction and both speed
corrections, and is needed only while the trial gap is at least r. -/
structure EdgePair (γ σ V H r : ℝ) (i : SpeedBand) (F : TrialBand ι j H)
    (G : TrialBand κ k₂ H) (Y W : ℝ → ℝ) : Prop where
  direction : σ = 1 ∨ σ = -1
  first : i ≠ j
  second : i ≠ k₂
  totalF : F.total H ≤ 2*V
  totalG : G.total H ≤ 2*V
  left : ∃ L : ℝ≥0, LipschitzOnWith L Y (Icc 0 H)
  right : ∃ L : ℝ≥0, LipschitzOnWith L W (Icc 0 H)
  speed : InSpeedBand H i Y
  law : ∀ᵐ t ∂volume.restrict (Icc 0 H), r ≤ W t - Y t →
    ∃ v w : ℝ, HasDerivAt Y v t ∧ HasDerivAt W w t ∧ |v| ≤ 3/2 ∧ |w| ≤ 3/2 ∧
      EdgeEvolution γ σ V (Y t) (W t) v w (fun x =>
        bandDensity F.X F.m F.φ t x + bandDensity G.X G.m G.φ t x)

variable {F : TrialBand ι j H} {G : TrialBand κ k₂ H}

/-- The maximizing time is chosen on the full prefix ending at the observation.
The half-gap bound first rules out a threshold crossing, then the sharp loss
is integrated only between the maximizer and that observation. -/
theorem EdgePair.retained (e : EdgePair γ σ V H r i F G Y W)
    (hg : 1 < γ) (hH : 0 ≤ H) (hv : V ≤ 1/24) (hr : 0 ≤ r) (h₀ : r < (W 0-Y 0)/2)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    ∃ s₀ ∈ Icc 0 t, (∀ s ∈ Icc 0 t, W s-Y s ≤ W s₀-Y s₀) ∧
      (1-12*V)*(W s₀-Y s₀) ≤ W t-Y t := by
  obtain ⟨L,hl⟩ := e.left
  obtain ⟨M,hm⟩ := e.right
  have half := edge_threshold F G hg e.direction e.first e.second hH hv
    e.totalF e.totalG hl hm e.speed hr h₀ e.law
  let d := W - Y
  let Q := fun u x => bandDensity F.X F.m F.φ u x + bandDensity G.X G.m G.φ u x
  have hsub : uIcc 0 H ⊆ Icc 0 H := (uIcc_of_le hH).subset
  have ha : AbsolutelyContinuousOnInterval d 0 H :=
    (hm.mono hsub).absolutelyContinuousOnInterval.sub (hl.mono hsub).absolutelyContinuousOnInterval
  have hd (u) (hu : u ∈ Icc 0 H) : 0 ≤ d u := hr.trans (h₀.le.trans (half u hu))
  have hder : ∀ᵐ u ∂volume.restrict (Icc 0 H),
      -(3/2) * (∫ z in (0:ℝ)..d u, Q u (Y u+z)) ≤ deriv d u := by
    filter_upwards [e.law,ae_restrict_mem measurableSet_Icc] with u he hu
    obtain ⟨v,w,hy,hw,hv',hw',he'⟩ := he (h₀.le.trans (half u hu))
    rw [show deriv d u = w-v from (hw.sub hy).deriv]
    exact he'.loss hg e.direction (by linarith) (sub_nonneg.mp (hd u hu)) hv' hw'
  have hc : ContinuousOn d (Icc 0 H) := hm.continuousOn.sub hl.continuousOn
  obtain ⟨s,hs,_,hmax⟩ := runningMass_attains hc ht
  refine ⟨s,hs,hmax,?_⟩
  have h := gap_loss (d := d) (Y := Y) (Q := Q) (M := d s)
    hs.1 hs.2 ht.2 (by norm_num : (0:ℝ) ≤ 3/2) ha hd hl.continuousOn
    (F.density_continuous.add G.density_continuous)
    (fun u hu x => add_nonneg (F.density_nonneg u hu x) (G.density_nonneg u hu x))
    (fun z _ => F.translate_pair G e.first e.second hH hl e.speed e.totalF e.totalG z)
    (fun u hu => hmax u (Icc_subset_Icc_left hs.1 hu)) hder
  change (1-12*V)*d s ≤ d t
  linarith only [h]

theorem EdgePair.previous (e : EdgePair γ σ V H r i F G Y W)
    (hg : 1 < γ) (hH : 0 ≤ H) (hv : V ≤ 1/24) (hr : 0 ≤ r) (h₀ : r < (W 0-Y 0)/2)
    {s t : ℝ} (ht : t ∈ Icc 0 H) (hs : s ∈ Icc 0 t) :
    (1-12*V)*(W s-Y s) ≤ W t-Y t := by
  obtain ⟨u,_,hmax,hkeep⟩ := e.retained hg hH hv hr h₀ ht
  exact (mul_le_mul_of_nonneg_left (hmax s hs) (by linarith : 0 ≤ 1-12*V)).trans hkeep

/-- A step with spacing at least ω before edge offsets.
This includes a comparison of a principal left edge with an ordinary
centre. Two endpoint offsets cost at most 2ω⁵ at each observation. -/
theorem EdgePair.offset {ω t x₀ x : ℝ} (e : EdgePair γ σ V H (2*ω^5) i F G Y W)
    (hg : 1 < γ) (hH : 0 ≤ H) (hv : V ≤ 1/24) (hw : 0 < ω) (hw' : ω ≤ 1/4)
    (ht : t ∈ Icc 0 H) (hinit : ω ≤ x₀) (hleft : x₀ - 2*ω^5 ≤ W 0 - Y 0)
    (hright : W t - Y t ≤ x + 2*ω^5) : ω/3 ≤ x := by
  have hsmall : ω^5 ≤ ω*(1/4)^4 := by
    rw [show ω^5 = ω*ω^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hw' 4) hw.le
  have hgap : 2*ω^5 < (W 0-Y 0)/2 := by linarith
  have hh := e.previous hg hH hv (by positivity) hgap ht (left_mem_Icc.mpr ht.1)
  have hp : 0 ≤ W 0 - Y 0 := by linarith
  linarith [mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)/2 ≤ 1-12*V) hp]



section Spacing
open Finset

/-- A span cannot exceed the number of consecutive gaps times their
largest length. The statement does not require a chosen enumeration. -/
theorem span_bound {S : Finset ℝ} {D : ℝ} (hd : 0 ≤ D)
    (hg : ∀ x y, Gap S x y → y-x ≤ D) :
    ∀ a ∈ S, ∀ b ∈ S, b-a ≤ ((S.card:ℝ)-1)*D := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert u S hu ih =>
    intro a ha b hb
    have hnot : u ∉ S := fun he => (lt_irrefl _) (hu u he)
    have hbu : b ≤ u := by
      rcases mem_insert.mp hb with rfl | hb'
      · exact le_rfl
      exact (hu b hb').le
    rw [card_insert_of_notMem hnot,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rcases mem_insert.mp ha with ha' | ha'
    · exact (sub_nonpos.mpr (hbu.trans_eq ha'.symm)).trans (by positivity)
    have hs : S.Nonempty := ⟨a,ha'⟩
    let v := S.max' hs
    have hv : v ∈ S := S.max'_mem hs
    have hlast : Gap (insert u S) v u := by
      refine ⟨mem_insert_of_mem hv,mem_insert_self _ _,hu _ hv,?_⟩
      intro x hx
      exact (mem_insert.mp hx).elim (fun h => Or.inr h.ge) (fun h => Or.inl (le_max' S x h))
    have hh (x y) (h : Gap S x y) : y-x ≤ D := by
      apply hg
      refine ⟨mem_insert_of_mem h.1,mem_insert_of_mem h.2.1,h.2.2.1,?_⟩
      intro c hc
      rcases mem_insert.mp hc with rfl | hc'
      · exact Or.inr (hu y h.2.1).le
      exact h.2.2.2 c hc'
    linarith only [hbu,ih hh a ha' v hv,hg v u hlast]

variable {N : ℕ} {z : ℕ → ℝ}

/-- The longest-gap rule gives spacing at least 1/N among the first N
principal labels, without assuming any lower bound on the mesh spacing. -/
theorem Schedule.distant (hz : Schedule z) {l n : ℕ}
    (hl : 1 ≤ l) (hln : l < n) (hn : n ≤ N) :
    1/(N:ℝ) ≤ |z n - z l| := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rcases le_or_gt n 2 with h | h
  · rw [show n=2 by omega,show l=1 by omega,hz.first,hz.second]
    have h2 : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    rw [div_le_iff₀ hN]
    norm_num
    linarith
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨a,b,⟨_,_,hab,hgap⟩,hmax,h1,h2⟩ := hz.step m (by omega)
  have hD : 0 ≤ b-a := sub_nonneg.mpr hab.le
  have hleft : -1 ∈ points z m := points_mem.mpr ⟨1,by omega,hz.second⟩
  have hright : 3 ∈ points z m := points_mem.mpr ⟨0,by omega,hz.first⟩
  have hspan := span_bound hD hmax _ hleft _ hright
  have hc : ((points z m).card:ℝ) ≤ N := by
    exact_mod_cast (show (points z m).card ≤ N from
      card_image_le.trans ((card_range m).le.trans (by omega)))
  have hlarge : 1/(N:ℝ) ≤ (b-a)/3 := by
    rw [div_le_iff₀ hN]
    linarith only [hspan,hD,mul_le_mul_of_nonneg_right hc hD]
  have hbefore : z l ∈ points z m := points_mem.mpr ⟨l-1,by omega,by rw [Nat.sub_add_cancel hl]⟩
  rcases hgap (z l) hbefore with hx | hx
  · exact hlarge.trans ((by linarith : (b-a)/3 ≤ z (m+1)-z l).trans (le_abs_self _))
  · exact hlarge.trans ((by linarith : (b-a)/3 ≤ -(z (m+1)-z l)).trans (neg_le_abs _))

theorem Schedule.ordered_gap (hz : Schedule z) {l n : ℕ}
    (hl : 1 ≤ l) (hl' : l ≤ N) (hn : 1 ≤ n) (hn' : n ≤ N) (h : z l < z n) :
    1/(N:ℝ) ≤ z n - z l := by
  have he : l ≠ n := fun e => h.ne (congrArg z e)
  rcases he.lt_or_gt with hln | hnl
  · simpa only [abs_of_pos (sub_pos.mpr h)] using hz.distant hl hln hn'
  simpa only [abs_sub_comm (z l),abs_of_pos (sub_pos.mpr h)] using hz.distant hn hnl hl'

end Spacing


section Principal
variable {N : ℕ} {z : ℕ → ℝ} {ω : ℝ} {X : ℕ → ℝ → ℝ}
  {A : TrialBand ι .a H} {C : TrialBand κ .k H}

def leftEdge (ω : ℝ) (X : ℕ → ℝ → ℝ) (l : ℕ) (t : ℝ) := X l t - ω^5

/-- Principal centres with launch data (9.1). The common displacement by
the radius cancels from both edge differences. -/
theorem Schedule.principal_gap (hz : Schedule z) (hg : 1 < γ) (hH : 0 ≤ H)
    (hv : V ≤ 1/24) (hw : 0 < ω) (hw' : ω ≤ 1/4) (hf : ω ≤ 1/(N:ℝ))
    (hstart : ∀ l, 1 ≤ l → l ≤ N → X l 0 = H/2 + 32*z l)
    {l n : ℕ} (hl : 1 ≤ l) (hl' : l ≤ N) (hn : 1 ≤ n) (hn' : n ≤ N)
    (h : z l < z n)
    (e : EdgePair γ (-1) V H (2*ω^5) .d A C (leftEdge ω X l) (leftEdge ω X n))
    {t : ℝ} (ht : t ∈ Icc 0 H) : 16*(z n-z l) ≤ X n t-X l t := by
  have hspace := hf.trans (hz.ordered_gap hl hl' hn hn' h)
  have hsmall : ω^5 ≤ ω*(1/4)^4 := by
    rw [show ω^5 = ω*ω^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hw' 4) hw.le
  have hgap : 2*ω^5 < (leftEdge ω X n 0-leftEdge ω X l 0)/2 := by
    unfold leftEdge
    rw [hstart l hl hl',hstart n hn hn']
    linarith
  have he := e.previous hg hH hv (by positivity) hgap ht (left_mem_Icc.mpr ht.1)
  simp only [leftEdge,hstart l hl hl',hstart n hn hn',sub_sub_sub_cancel_right,
    add_sub_add_left_eq_sub] at he
  have hfac : (1:ℝ)/2 ≤ 1-12*V := by linarith
  linarith only [he,mul_le_mul_of_nonneg_right hfac (by linarith : 0 ≤ 32*z n-32*z l)]

theorem Schedule.passage_minimum {hN : 0 < N} (hz : Schedule z)
    (hg : 1 < γ) (hH : 0 ≤ H) (hv : V ≤ 1/24)
    (hw : 0 < ω) (hw' : ω ≤ 1/4) (hf : ω ≤ 1/(N:ℝ))
    (hstart : ∀ l, 1 ≤ l → l ≤ N → X l 0 = H/2 + 32*z l)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ N)
    (e : ∀ l, 1 ≤ l → l ≤ N → z l < z n →
      EdgePair γ (-1) V H (2*ω^5) .d A C (leftEdge ω X l) (leftEdge ω X n))
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    raw hN z (fun l => X l t) (X n t) = z n-X n t := by
  apply at_passage hn hn'
  intro l hl hl' h
  exact hz.principal_gap hg hH hv hw hw' hf hstart hl hl' hn hn' h (e l hl hl' h) ht

end Principal

section Ordinary
open Real
variable {ω K D : ℝ}

/-- A share estimate on *rates* in one launch, with arbitrary nonnegative
constant D. No enumeration of the eligible portion of the grid is fixed. -/
structure Supply (ω K D h : ℝ) (m f : ℝ → ℝ) : Prop where
  growth : ∃ R b : ℝ → ℝ, AbsolutelyContinuousOnInterval m 0 h ∧ m 0 = 0 ∧
    IntervalIntegrable R volume 0 h ∧ IntervalIntegrable b volume 0 h ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 h), 0 ≤ b t ∧ b t ≤ D*√ω*f t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 h), deriv m t = R t*m t+b t) ∧
    (∫ t in (0:ℝ)..h, |R t|) ≤ K

theorem Supply.cap {h : ℝ} {m f : ℝ → ℝ} (e : Supply ω K D h m f)
    (ht : 0 ≤ h) (hf : IntervalIntegrable f volume 0 h) :
    0 ≤ m h ∧ m h ≤ (exp K*D)*√ω*(∫ t in (0:ℝ)..h, f t) := by
  obtain ⟨R,b,hm,h₀,hi,hb,hn,he,hk⟩ := e.growth
  have hp := hn.mono (fun _ h => h.1)
  have hbounds := birth_factor ht hm h₀.ge hi hb hp he hk
  rw [h₀,zero_add] at hbounds
  have hu := intervalIntegral.integral_mono_ae_restrict ht hb (hf.const_mul (D*√ω))
    (hn.mono (fun _ h => h.2))
  rw [intervalIntegral.integral_const_mul] at hu
  refine ⟨(mul_nonneg (exp_pos _).le
    (intervalIntegral.integral_nonneg_of_ae_restrict ht hp)).trans hbounds.1,?_⟩
  exact hbounds.2.trans ((mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq (by ring))

/-- Equation (8.9) from launch-time spacing and a common share cap.
Each launch has its own elapsed time and total birth rate. -/
theorem ordinary_window {α β : Type} [Fintype α] [Fintype β] {φ : ℝ → ℝ}
    (hg : 1 < γ) (hv : V ≤ 1/24) (hφ : IsLeafKernel φ)
    (hw : 0 < ω) (hw' : ω ≤ 1/4) (hD : 0 ≤ D)
    (H : κ → ℝ) (f : κ → ℝ → ℝ) (X m : κ → ι → ℝ → ℝ)
    (A : ∀ u, TrialBand α .a (H u)) (C : ∀ u, TrialBand β .k (H u))
    (ht : ∀ u, 0 ≤ H u)
    (hf : ∀ u, IntervalIntegrable (f u) volume 0 (H u))
    (hn : ∀ u, ∀ᵐ t ∂volume.restrict (Icc 0 (H u)), 0 ≤ f u t)
    (hs : ∀ u l, Supply ω K D (H u) (m u l) (f u))
    (he : ∀ u, OrdinaryMotion γ V ω (H u) (A u) (C u) (X u) (m u))
    (x : ℝ) :
    (∫ z in Icc x (x+4*ω^5), ∑ u, ∑ l, m u l (H u) *
      leafShape φ (ω^5) (z-X u l (H u))) ≤
      (exp K*D)*√ω*(∑ u, ∫ t in (0:ℝ)..H u, f u t) := by
  let Y := fun u l => X u l (H u)
  let M := fun u l => m u l (H u)
  let birth := fun u => ∫ t in (0:ℝ)..H u, f u t
  have hb (u) : 0 ≤ birth u := intervalIntegral.integral_nonneg_of_ae_restrict (ht u) (hn u)
  have hn' (u l) : 0 ≤ M u l := ((hs u l).cap (ht u) (hf u)).1
  refine (ordinary_integral_le hφ hw Y M hn' _).trans ?_
  have hsep (u l l') (hl : 0 < M u l) (hl' : 0 < M u l') (hne : l ≠ l') :
      (ω-ω^5)/2 ≤ |Y u l - Y u l'| := by
    have h := (he u).separated hg hv hw hw' (ht u) l l' hl hl' hne (H u)
      (right_mem_Icc.mpr (ht u))
    exact le_trans (by linarith [pow_pos hw 5] : (ω-ω^5)/2 ≤ ω/2) h
  exact (local_leaf_mass (B := ∑ u, birth u) (V := 1) (D := exp K*D)
    hφ hw hw' Y M birth hsep hn' hb (by positivity)
    (fun u l => ((hs u l).cap (ht u) (hf u)).2) (by simp) x).trans_eq (by unfold birth; ring)
end Ordinary

end Glass.Reverse12
#print axioms Glass.Reverse12.EdgePair.retained
#print axioms Glass.Reverse12.EdgePair.offset
#print axioms Glass.Reverse12.Schedule.distant
#print axioms Glass.Reverse12.Schedule.passage_minimum
#print axioms Glass.Reverse12.ordinary_window
