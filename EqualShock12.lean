import Paper.Sections.Control
import Main12

/-! Section 2.2, after (2.8). Use exactly the ceiling count of shocks
with one common strength. An isentropic reset is included in each slot. -/
open Set
namespace Glass.EqualShock12

theorem equal_crossings {γ : ℝ} (hg : 1 < γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ r H : ℝ, 0 < r → r ≤ 1/2 → 0 < H →
      ∃ (n : ℕ) (b : ℝ), (n+1) = ⌈H / jump γ r⌉₊ ∧
        0 < b ∧ b ≤ r ∧ H = ((n:ℝ)+1) * jump γ b ∧
        (n:ℝ)+1 ≤ B * (1+H/r^3) := by
  obtain ⟨B,hB,hs⟩ := shock_crossings hg
  refine ⟨B,hB,?_⟩
  intro r H hr hr' hH
  obtain ⟨m,_,_,_,_,hb,_,_,hm,_⟩ := hs r H hr hr' hH.le
  have hd := jump_pos hg hr
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.one_le_ceil_iff.mpr (div_pos hH hd)))
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have hu : H / ((n:ℝ)+1) ≤ jump γ r := by
    rw [div_le_iff₀ hpos, mul_comm, ← div_le_iff₀ hd]
    simpa only [hn,Nat.cast_succ] using Nat.le_ceil (H / jump γ r)
  have hl : jump γ 0 < H / ((n:ℝ)+1) := by rw [jump_zero]; exact div_pos hH hpos
  have hj : ContinuousOn (jump γ) (Icc 0 r) :=
    fun x _ => (jump_deriv hg x).continuousAt.continuousWithinAt
  obtain ⟨b,hb',he⟩ := intermediate_value_Icc hr.le hj (show _ ∈ Icc _ _ from ⟨hl.le,hu⟩)
  refine ⟨n,b,hn.symm,(jump_strictMono hg).lt_iff_lt.mp (hl.trans_eq he.symm),
    hb'.2,?_,le_trans ?_ hb⟩
  · rw [he, mul_div_cancel₀ _ hpos.ne']
  · have hc : n+1 ≤ m+1 := by
      change n.succ ≤ m+1
      rw [← hn,hm]
      exact Nat.ceil_le_floor_add_one _
    exact_mod_cast hc

/-- Each successive pair is joined over one fixed slot and has entropy
difference exactly the shock gain at b. The witnesses are constructed by
shock_step, which uses a single wave, an isentropic reset and waiting. -/
inductive Slots (γ L R A b : ℝ) (p : State) (v : State) : ℕ → State → Prop
  | one {w} (gain : entropy γ v = entropy γ w + jump γ b)
      (reach : Reach γ L (A*L) p R (const w) v) : Slots γ L R A b p v 0 w
  | more {i w z} (gain : entropy γ z = entropy γ w + jump γ b)
      (reach : Reach γ L (A*L) p R (const w) z)
      (rest : Slots γ L R A b p v i z) : Slots γ L R A b p v (i+1) w

theorem Slots.join {γ L R A b : ℝ} {u v p : State} {n : ℕ} (hg : 1 < γ)
    (h : Slots γ L R A b p v n u) :
    Reach γ L (((n:ℝ)+1)*(A*L)) p R (const u) v := by
  induction h with
  | one _ h => simpa using h
  | @more i w z _ h _ ih =>
    rw [Nat.cast_succ,show ((i:ℝ)+1+1)*(A*L) = A*L+((i:ℝ)+1)*(A*L) by ring]
    exact reach_trans hg h ih

theorem equal_slots {γ : ℝ} (hg : 1 < γ) {K : Set State} (hK : IsCompact K)
    (hk : K ⊆ {p | Physical γ p}) :
    ∃ d r A B : ℝ, 0 < d ∧ 0 < r ∧ 0 < A ∧ 0 < B ∧
      ∀ p ∈ K, ∀ L ρ : ℝ, 0 < L → 0 < ρ → ρ ≤ r →
      ∀ u v : State, Physical γ u → Physical γ v → ‖u-p‖ ≤ d*ρ → ‖v-p‖ ≤ d*ρ →
      let H := entropy γ v - entropy γ u
      (H = 0 → Reach γ L (A*L) p ρ (const u) v) ∧
      (0 < H → ∃ (n : ℕ) (b : ℝ), (n+1) = ⌈H / jump γ (d*ρ)⌉₊ ∧
        0 < b ∧ b ≤ d*ρ ∧ H = ((n:ℝ)+1)*jump γ b ∧
        (n:ℝ)+1 ≤ B*(1+H/ρ^3) ∧ Slots γ L ρ A b p v n u) := by
  obtain ⟨c,r,A,hc,hr,hA,step⟩ := shock_step isentropic_control hg hK hk
  obtain ⟨B,hB,split⟩ := equal_crossings hg
  let d := min c 1
  have hd : 0 < d := lt_min hc one_pos
  refine ⟨d,min r (1/2),A,B*(1+(d^3)⁻¹),hd,by positivity,hA,by positivity,?_⟩
  intro p hp L ρ hL hρ hρr u v hu hv hup hvp H
  have hbudget : d*ρ ≤ c*ρ := mul_le_mul_of_nonneg_right (min_le_left c 1) hρ.le
  have hdρ := mul_pos hd hρ
  have hs := fun b => step p hp L ρ b hL hρ (le_min_iff.mp hρr).1
  constructor
  · intro hzero
    apply hs 0 le_rfl (hdρ.le.trans hbudget) u v hu hv (hup.trans hbudget) (hvp.trans hbudget)
    rw [jump_zero,add_zero]
    exact sub_eq_zero.mp hzero
  intro hH
  have hsmall : d*ρ ≤ 1/2 :=
    (mul_le_of_le_one_left hρ.le (min_le_right c 1)).trans (le_min_iff.mp hρr).2
  obtain ⟨n,b,hn,hb,hb',he,hcount⟩ := split (d*ρ) H hdρ hsmall hH
  refine ⟨n,b,hn,hb,hb',he,?_,?_⟩
  · have hscale : 1 + H/(d*ρ)^3 ≤ (1+(d^3)⁻¹)*(1+H/ρ^3) := by
      rw [mul_pow, div_mul_eq_div_div_swap, div_eq_mul_inv (H/ρ^3)]
      linarith only [show 0 ≤ H/ρ^3 by positivity,show 0 < (d^3)⁻¹ by positivity]
    rw [mul_assoc]
    exact hcount.trans (mul_le_mul_of_nonneg_left hscale hB.le)
  have hstep := hs b hb.le (hb'.trans hbudget)
  have hgain := jump_pos hg hb
  have aux (i : ℕ) :
      ∀ w : State, Physical γ w → ‖w-p‖ ≤ d*ρ →
      entropy γ v - entropy γ w = ((i:ℝ)+1)*jump γ b → Slots γ L ρ A b p v i w := by
    induction i with
    | zero =>
      intro w hw hwp hwv
      rw [Nat.cast_zero, zero_add, one_mul] at hwv
      have h : entropy γ v = entropy γ w + jump γ b := by linarith only [hwv]
      exact .one h (hstep w v hw hv (hwp.trans hbudget) (hvp.trans hbudget) h)
    | succ i ih =>
      intro w hw hwp hwv
      rw [Nat.cast_succ] at hwv
      have hmid : entropy γ w + jump γ b ∈ Icc (entropy γ w) (entropy γ v) :=
        ⟨le_add_of_nonneg_right hgain.le,by
          linarith only [hwv,hgain,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hgain.le]⟩
      obtain ⟨z,hz,hzp,hzS⟩ := entropy_between hg hw hv hwp hvp hmid
      exact .more hzS (hstep w z hw hz (hwp.trans hbudget) (hzp.trans hbudget) hzS)
        (ih z hz hzp (by linarith only [hwv,hzS]))
  exact aux n u hu hup he

theorem constant_equal : ConstantControl := by
  intro γ hg K hK hk
  obtain ⟨d,r,A,B,hd,hr,hA,hB,chain⟩ := equal_slots hg hK hk
  refine ⟨d,r,A*(1+B),hd,hr,by positivity,?_⟩
  intro p hp L ρ hL hρ hr' u v hu hv hup hvp hgap
  obtain ⟨zero,more⟩ := chain p hp L ρ hL hρ hr' u v hu hv hup hvp
  rcases hgap.eq_or_lt with h|h
  · apply reach_wait hg hL (zero h.symm)
    rw [← h,zero_div,add_zero,mul_one]
    linarith only [mul_pos (mul_pos hA hB) hL]
  obtain ⟨n,b,_,_,_,_,hn,hslots⟩ := more h
  apply reach_wait hg hL (hslots.join hg)
  refine (mul_le_mul_of_nonneg_right hn (mul_pos hA hL).le).trans ?_
  linarith only [mul_pos (mul_pos hA hL)
    (show 0 < 1+(entropy γ v - entropy γ u)/ρ^3 by positivity)]

theorem reduction (termination : TerminationTarget) : UniformLocalTarget12 ∧ GlobalTarget :=
  ⟨local_of_termination12 termination constant_equal,
    global_of_termination termination constant_equal⟩

end Glass.EqualShock12
