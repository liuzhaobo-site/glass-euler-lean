import GraphSweep12

/-! Stop each flight at an arbitrary transverse graph. The comparison of
the stopped and synchronous cuts uses the intermediate value theorem on
the flight itself, and requires no spatial monotonicity of the graph. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace Glass.Evolution12.Run.Graph
open New12
variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ κ X δ C S D A V M B : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
  {Γ : ℝ → ℝ}

def alive (G : FrontHistory) (_γ : ℝ) (Γ : ℝ → ℝ) (k : ℕ) (i : Fin (G.b k).m) : Prop :=
  G.t k ≤ Γ (slabPos (G.b k) (G.t k) i)
instance (G : FrontHistory) (γ : ℝ) (Γ : ℝ → ℝ) (k : ℕ) (i : Fin (G.b k).m) :
    Decidable (alive G γ Γ k i) := by unfold alive; infer_instance

structure Stops (G : FrontHistory) (γ : ℝ) (Γ : ℝ → ℝ) where
  t : ∀ k, Fin (G.b k).m → ℝ
  valid : ∀ k ≤ G.N, ∀ i, t k i ∈ Icc (G.t k) (G.t (k+1))
  early : ∀ k ≤ G.N, ∀ i, ¬ alive G γ Γ k i → t k i = G.t k
  late : ∀ k ≤ G.N, ∀ i, G.t (k+1) ≤ Γ (slabPos (G.b k) (G.t (k+1)) i) →
    alive G γ Γ k i ∧ t k i = G.t (k+1)
  lower : ∀ k ≤ G.N, ∀ i, t k i < G.t (k+1) → Γ (slabPos (G.b k) (t k i) i) ≤ t k i
  upper : ∀ k ≤ G.N, ∀ i, G.t k < t k i → t k i ≤ Γ (slabPos (G.b k) (t k i) i)

theorem stops (r : Run G ι γ X δ C S K m) (hk₀ : 0 < κ) (h : Secants G Γ κ) (hc : Continuous Γ) : Nonempty (Stops G γ Γ) := by
  have H (k : ℕ) (i : Fin (G.b k).m) : ∃ t : ℝ, k ≤ G.N →
      t ∈ Icc (G.t k) (G.t (k+1)) ∧
      (¬ alive G γ Γ k i → t = G.t k) ∧
      (G.t (k+1) ≤ Γ (slabPos (G.b k) (G.t (k+1)) i) →
        alive G γ Γ k i ∧ t = G.t (k+1)) ∧
      (t < G.t (k+1) → Γ (slabPos (G.b k) t i) ≤ t) ∧
      (G.t k < t → t ≤ Γ (slabPos (G.b k) t i)) := by
    by_cases hk : k ≤ G.N
    · have ht : G.t k ≤ G.t (k+1) :=
        r.time (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
      by_cases he : G.t (k+1) ≤ Γ (slabPos (G.b k) (G.t (k+1)) i)
      · have ha : alive G γ Γ k i := by
          unfold alive
          have hp := h k hk i _ ⟨le_rfl,ht⟩ _ ⟨ht,le_rfl⟩ ht
          linarith only [hp,mul_nonneg hk₀.le (sub_nonneg.mpr ht),he]
        exact ⟨_,fun _ => ⟨⟨ht,le_rfl⟩,fun hx => (hx ha).elim,fun _ => ⟨ha,rfl⟩,
          fun hx => (lt_irrefl _ hx).elim,fun _ => he⟩⟩
      by_cases ha : alive G γ Γ k i
      · let f := fun t => t-Γ (slabPos (G.b k) t i)
        have hc : Continuous f := by unfold f slabPos; fun_prop
        obtain ⟨t,ht',he'⟩ := intermediate_value_Icc ht hc.continuousOn
          (show (0:ℝ) ∈ Icc (f (G.t k)) (f (G.t (k+1))) from
            ⟨sub_nonpos.mpr ha,(sub_pos.mpr (lt_of_not_ge he)).le⟩)
        have hh := sub_eq_zero.mp he'
        exact ⟨t,fun _ => ⟨ht',fun hx => (hx ha).elim,fun hx => (he hx).elim,
          fun _ => hh.ge,fun _ => hh.le⟩⟩
      exact ⟨_,fun _ => ⟨⟨le_rfl,ht⟩,fun _ => rfl,fun hx => (he hx).elim,
        fun _ => (lt_of_not_ge ha).le,fun hx => (lt_irrefl _ hx).elim⟩⟩
    exact ⟨0,fun hx => (hk hx).elim⟩
  choose t ht using H
  exact ⟨⟨t,fun k hk i => (ht k i hk).1,fun k hk i => (ht k i hk).2.1,
    fun k hk i => (ht k i hk).2.2.1,fun k hk i => (ht k i hk).2.2.2.1,
    fun k hk i => (ht k i hk).2.2.2.2⟩⟩

variable (Z : Stops G γ Γ)

def Stops.finish (k : ℕ) (i : Fin (G.b k).m) := slabPos (G.b k) (Z.t k i) i


private theorem stop_sign {l r a b x : ℝ} {X : ℝ → ℝ}
    (hs : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t → s-Γ (X s) < t-Γ (X t))
    (hc : Continuous X) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r)
    (h₁ : a < r → Γ (X a) ≤ a) (h₂ : l < a → a ≤ Γ (X a))
    (h₃ : b < r → Γ x ≤ b) (h₄ : l < b → b ≤ Γ x) :
    X a ≤ x ↔ X b ≤ x := by
  have key (s : ℝ) (h : s ∈ uIcc a b) (he : X s = x) : a = b := by
    have hm : s ∈ Icc l r := uIcc_subset_Icc ha hb h
    rcases lt_trichotomy a b with hab|hab|hab
    · rw [uIcc_of_le hab.le] at h
      have hΓ := h₄ (ha.1.trans_lt hab)
      rcases h.1.eq_or_lt with hax|hax
      · rw [← hax] at he
        linarith [show Γ x ≤ a by rw [← he]; exact h₁ (hab.trans_le hb.2)]
      have ht := hs a ha s hm hax
      rw [he] at ht
      linarith [h.2,h₁ (hab.trans_le hb.2)]
    · exact hab
    · rw [uIcc_of_ge hab.le] at h
      have hΓ := h₃ (hab.trans_le ha.2)
      rcases h.2.eq_or_lt with hax|hax
      · rw [hax] at he
        linarith [show a ≤ Γ x by rw [← he]; exact h₂ (hb.1.trans_lt hab)]
      have ht := hs s hm a ha hax
      rw [he] at ht
      linarith [h.1,h₂ (hb.1.trans_lt hab)]
  constructor
  · intro hx
    by_contra! hn
    obtain ⟨s,hs',he⟩ := intermediate_value_uIcc hc.continuousOn
      (show x ∈ uIcc (X a) (X b) by rw [uIcc_of_le (hx.trans hn.le)]; exact ⟨hx,hn.le⟩)
    exact hn.not_ge ((key s hs' he) ▸ hx)
  · intro hx
    by_contra! hn
    obtain ⟨s,hs',he⟩ := intermediate_value_uIcc hc.continuousOn
      (show x ∈ uIcc (X a) (X b) by rw [uIcc_of_ge (hx.trans hn.le)]; exact ⟨hx,hn.le⟩)
    exact hn.not_ge ((key s hs' he).symm ▸ hx)

theorem Stops.test (hk₀ : 0 < κ) (h : Secants G Γ κ)
    {k : ℕ} (hk : k ≤ G.N) (i : Fin (G.b k).m) (x : ℝ) :
    Z.finish k i ≤ x ↔
      slabPos (G.b k) (max (G.t k) (min (G.t (k+1)) (Γ x))) i ≤ x := by
  have ht := (Z.valid k hk i).1.trans (Z.valid k hk i).2
  refine stop_sign (Γ := Γ) (X := fun t => slabPos (G.b k) t i) ?_
    (by unfold slabPos; fun_prop) (Z.valid k hk i)
    ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩ (Z.lower k hk i) (Z.upper k hk i) ?_ ?_
  · intro s hs t ht hst
    exact sub_pos.mp ((mul_pos hk₀ (sub_pos.mpr hst)).trans_le (h k hk i s hs t ht hst.le))
  · intro h'
    have hh := (min_lt_iff.mp ((max_lt_iff.mp h').2)).resolve_left (lt_irrefl _)
    exact le_max_of_le_right (le_min hh.le le_rfl)
  · intro h'
    exact max_le ((lt_max_iff.mp h').resolve_left (lt_irrefl _) |>.le.trans (min_le_right _ _))
      (min_le_right _ _)

end Glass.Evolution12.Run.Graph
