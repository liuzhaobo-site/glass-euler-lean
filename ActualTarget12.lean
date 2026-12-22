import BeforeTarget12
import GroupedTail12
import MarkedGrid12

/-! The same caps control all targets before passage and during their
designated overlap. Exceptions after passage are counted per group. -/
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted.RateMap
open Rank Layout
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T K b σ C t y w : ℝ} {L N n m : ℕ} {F : MeshRun (Fin L) κ ν N n H}
    {H₀ φ : ℝ → ℝ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {W : Tags N → ℝ}

def targetCoeff := (4:ℝ)^8*exp 1

structure TargetBounds (a : TrialBand (Fin L) .a H) (J : Finset (Fin L))
    (D : Fin L → κ → ℝ) (Y : κ → ℝ → ℝ) (H₀ : ℝ → ℝ) (w : ℝ)
    (hm : 0 < m) (z : ℕ → ℝ) (P : ℝ → ℕ → ℝ) (M δ : ℝ)
    (B : Fin L → ℝ) (bad : Fin L → Finset (Fin L)) : Prop where
  nonneg : ∀ l, 0 ≤ B l
  sum : (∑ l, B l) ≤ 2*targetCoeff*M
  card : ∀ i, (bad i).card ≤ m
  grouped_cap : ∀ t ∈ Icc 0 H, ∀ l ∉ J, ∀ y, |a.X l t-y| ≤ 2*w →
    ∀ j, grouped a H₀ w t j l → missed B bad δ a (gridFactor hm z P y t) t l j
  overlap : ∀ t ∈ Icc 0 H, ∀ l i, D l i = 1 → ∀ y, |a.X l t-y| ≤ 2*w →
    |Y i t-y| ≤ 2*w → gridFactor hm z P y t * a.m l t ≤ B l

variable (A : Fin L ≃ (Fin m × Tags N) ⊕ LaunchSlot H N)
    (D₀ : κ ≃ Fin m ⊕ LaunchSlot H N) (e : Equiv.Perm (Fin L))

def targetCaps (b σ : ℝ) (W : Tags N → ℝ) (l : Fin L) :=
  Sum.elim (fun q : Fin m × Tags N =>
    cap (σ*b^3) targetCoeff (∑ i, W i) (W q.2) (q.1.val+1)) (fun _ => 0) (A (e l))

theorem targetCaps_sum (hb : 0 < b) (hs : 0 < σ) (hW : ∀ i, 0 ≤ W i) :
    (∑ l, targetCaps A e b σ W l) ≤ 2*targetCoeff*(σ*b^3) := by
  unfold targetCaps
  rw [Equiv.sum_comp e (fun j => Sum.elim (fun q : Fin m × Tags N =>
        cap (σ*b^3) targetCoeff (∑ i, W i) (W q.2) (q.1.val+1)) (fun _ => 0) (A j)),
      Equiv.sum_comp A,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  simpa only [← Fin.sum_univ_eq_sum_range] using
    (sum_caps W hW (show 0 < σ*b^3 by positivity) (show 0 ≤ targetCoeff by unfold targetCoeff; positivity) m)

set_option maxHeartbeats 620000 in
omit [Fintype κ] [Fintype ν] in
theorem targets_actual (hc : IsCutProfile H₀) (hm : 0 < m) (hz : Glass.Reverse12.Schedule z)
    (hN : 0 < N) (hw : meshWidth 0 N ≤ 1/(m:ℝ)) (hb : 0 < b) (hs : 0 < σ)
    (hW : ∀ i, 0 ≤ W i) (hcap : ∀ i, W i ≤ cellFactor m 1 C * √(meshWidth 0 N))
    {centers : ν → ℝ} (shape : Shapes F.a F.d F.k centers φ (meshWidth 0 N))
    (hshare : SharedSpeed F.a H₀ (meshWidth 0 N))
    (hupper : ∀ l, ∀ t ∈ Icc 0 H, F.a.m l t ≤ exp 1 * F.a.m l 0)
    (hgap : ∀ t ∈ Icc 0 H, ∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
      z i < z j → 16*(z j-z i) ≤ P t j-P t i)
    (hp : ∀ j : Fin m, ∀ t, F.d.X (D₀.symm (.inl j)) t = P t (j.val+1))
    (h₂ : ∀ q : Fin m × Tags N, F.a.m (e.symm (A.symm (.inl q))) 0 =
      targetMass b σ (∑ i, W i) (W q.2) (meshCenter N q.2) z (q.1.val+1))
    (h₃ : ∀ q : Fin m × Tags N, ∃ t ∈ Icc 0 H,
      F.a.X (e.symm (A.symm (.inl q))) t = meshCenter N q.2 ∧
      F.d.X (D₀.symm (.inl q.1)) t = meshCenter N q.2) :
    ∃ B bad, TargetBounds F.a (labels (second A) e) (designated A D₀ ∘ e)
      F.d.X H₀ (meshWidth 0 N) hm z P (σ*b^3)
      (tailFactor m 1 C (exp 1) (σ*b^3)*√(meshWidth 0 N)) B bad := by
  let tag := fun q : Fin m × Tags N => e.symm (A.symm (.inl q))
  let Y := fun j : Fin m => F.d.X (D₀.symm (.inl j))
  let B := targetCaps A e b σ W
  have hw₀ := mesh_width_pos 0 hN
  have hsum : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun _ _ => hW _
  choose τ htau hpass using h₃
  have ha (l) (s) (hs : s ∈ Icc 0 H) (t) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
      (t-s)/2 ≤ F.a.X l t-F.a.X l s := by
    linarith only [(acoustic_secants (F.a.lip l) (shape.left l).1 hs ht hst).1]
  have hd (j : Fin m) (s) (hs : s ∈ Icc 0 H) (t) (ht : t ∈ Icc 0 H) (hst : s ≤ t) :
      Y j t ≤ Y j s ∧ Y j s-Y j t ≤ 3*(t-s)/2 := by
    have h := acoustic_secants (F.d.lip (D₀.symm (.inl j))) (shape.right _).1 hs ht hst
    unfold Y
    constructor <;> linarith only [h,hst]
  have hP (s) (hs : s ∈ Icc 0 H) (t) (ht : t ∈ Icc 0 H) (hst : s ≤ t)
      (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ m) : P t j ≤ P s j ∧ P s j-P t j ≤ 3*(t-s)/2 := by
    let i : Fin m := ⟨j-1,by omega⟩
    rw [show j = i.val+1 by change j = (j-1)+1; omega,← hp,← hp]
    exact hd i s hs t ht hst
  have hmass (q : Fin m × Tags N) (t) (ht : t ∈ Icc 0 H) :
      F.a.m (tag q) t ≤ exp 1*targetMass b σ (∑ i, W i) (W q.2) (meshCenter N q.2) z (q.1.val+1) := by
    rw [← h₂ q]
    exact hupper _ t ht
  have hpre (q : Fin m × Tags N) (t) (ht : t ∈ Icc 0 H) (y)
      (hy : |F.a.X (tag q) t-y| ≤ 2*meshWidth 0 N)
      (h : t ≤ τ q ∨ |Y q.1 t-y| ≤ 2*meshWidth 0 N) :
      gridFactor hm z P y t * F.a.m (tag q) t ≤ B (tag q) := by
    have hp₀ : P (τ q) (q.1.val+1) = meshCenter N q.2 := (hp _ _).symm.trans (hpass q).2
    have hx₀ : F.a.X (tag q) (τ q) = meshCenter N q.2 := (hpass q).1
    have ht₀ := htau q
    have hr := (meshCenter_mem hN q.2).1
    have hM := hmass q t ht
    simp only [B,tag,targetCaps,e.apply_symm_apply,A.apply_symm_apply,Sum.elim_inl]
    rw [← hx₀] at hp₀ hr hM
    rcases le_total t (τ q) with hle|hle
    · exact hz.before_cap hm (by omega) (by omega) hw₀ hw hy hle (ha _ t ht _ ht₀ hle)
        (fun j hj hj' => (hP t ht _ ht₀ hle j hj hj').2) hr hp₀
        (fun j hj hj' => hgap _ ht₀ j _ hj hj' (by omega) (by omega)) hs hb hsum
        (hW _) (exp_pos _).le hM
    have hnear : |F.a.X (tag q) (τ q)-y| ≤ 2*meshWidth 0 N := by
      rcases h with he|he
      · rwa [he.antisymm hle] at hy
      have hy₀ : Y q.1 (τ q) = meshCenter N q.2 := (hpass q).2
      rw [abs_le]
      constructor <;> linarith only [hx₀,hy₀,(hd q.1 _ ht₀ _ ht hle).1,
        ha (tag q) _ ht₀ _ ht hle,hle,abs_le.mp hy,abs_le.mp he]
    have hpath := (theta_near (z := z) (Y := P (τ q)) hm hw₀ hw hnear).trans
      (mul_le_mul_of_nonneg_left (theta_vertical (fun j hj hj' => (hP _ ht₀ _ ht hle j hj hj').1))
        (by norm_num : (0:ℝ) ≤ 4))
    have hcap' := hz.target_cap (by omega) (by omega) hr hp₀
      (fun j hj hj' => hgap _ ht₀ j _ hj hj' (by omega) (by omega)) hs hb hsum
      (hW _) (exp_pos _).le hpath hM
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hcap'
      (by norm_num : (0:ℝ) ≤ 4^8)).trans_eq ?_)
    · rw [mul_pow,mul_inv_rev,gridFactor]
      ring
    unfold cap targetCoeff
    ring
  refine ⟨B,stopped F.a H₀ tag τ,?_,targetCaps_sum A e hb hs hW,?_,?_,?_⟩
  · intro l
    unfold B targetCaps
    cases h : A (e l) with
    | inl q => simp only [Sum.elim_inl,cap,targetCoeff]; have := hW q.2; positivity
    | inr j => exact le_rfl
  · refine stopped_card (Y := Y) hc hN hshare htau ?_ ?_ hpass
    · intro q s hs t ht hst
      linarith only [ha (tag q) _ hs _ ht hst,hst]
    exact fun i _ hs _ ht hst => (hd i _ hs _ ht hst).1
  · intro t ht l hl y hy j hj
    have htag : ∃ q, tag q = l := by
      cases h : A (e l) with
      | inl q => exact ⟨q,e.symm_apply_eq.mpr (A.symm_apply_eq.mpr h.symm)⟩
      | inr k => exact False.elim (hl (by simp [labels,second_iff,h]; exact ⟨k.1,k.2,rfl⟩))
    obtain ⟨q,rfl⟩ := htag
    rcases le_total t (τ q) with h|h
    · exact Or.inl (hpre q t ht y hy (Or.inl h))
    exact Or.inr ⟨late_mem hc hN hj h,hz.stopped_target (by omega) (meshCenter_mem hN q.2).1
      hb hs hsum (hW _) (exp_pos _).le (hcap _) (hmass q t ht)⟩
  intro t ht l i hflag y hy hy'
  have htag : ∃ q : Fin m × Tags N, A (e l) = Sum.inl q ∧ D₀ i = Sum.inl q.1 := by
    by_contra h
    rw [Function.comp_apply,designated,ite_eq_right h] at hflag
    exact zero_ne_one hflag
  obtain ⟨q,hq,hi⟩ := htag
  have hq' : tag q = l := e.symm_apply_eq.mpr (A.symm_apply_eq.mpr hq.symm)
  rw [← hq'] at hy ⊢
  rw [← D₀.symm_apply_eq.mpr hi.symm] at hy'
  exact hpre q t ht y hy (Or.inr hy')

end Glass.Reverse12.Weighted.RateMap
