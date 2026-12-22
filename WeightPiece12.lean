import WeightFlow12

/-! One-front weighted rate. Keep both the favourable unweighted
dissipation and the exact sign-dependent variation in the weights. -/
noncomputable section
open Real Set
namespace Glass.MixedGrid12
open New12 Initial12 Evolution12 Evolution12.Run

def defectFlux (s c₀ u : ℝ) := |u| * (c₀-s)
def priced (κ : ℝ) (w : ℝ → ℝ) (s c₀ u : ℝ) := (1 + κ*w u) * defectFlux s c₀ u

def switching (u v : ℝ) :=
  if decide (0 < u) = decide (0 < v) then 0 else |u|

theorem switching_le (u v : ℝ) : switching u v ≤ |u-v| := by
  unfold switching
  split
  · exact abs_nonneg _
  next h =>
    by_cases h₁ : 0 < u
    · have h₂ : v ≤ 0 := le_of_not_gt (fun h' => h (decide_eq_decide.mpr (iff_of_true h₁ h')))
      rw [abs_of_pos h₁,abs_of_pos (by linarith : 0 < u-v)]
      linarith
    have h₂ : 0 < v := lt_of_not_ge
      (fun h' => h (decide_eq_decide.mpr (iff_of_false h₁ (not_lt.mpr h'))))
    rw [abs_of_nonpos (le_of_not_gt h₁),abs_of_neg (by linarith : u-v < 0)]
    linarith

structure ReservePair (H σ : ℝ) (D P Q : ℝ → ℝ) : Prop where
  left : ∀ u, P u ∈ Icc (0:ℝ) H
  right : ∀ u, Q u ∈ Icc (0:ℝ) H
  sign : ∀ u v, (0 < u ↔ 0 < v) → P u = P v
  change : ∀ v, Q v-P v = σ*D v

namespace ReservePair
variable {H σ : ℝ} {D P Q : ℝ → ℝ} (h : ReservePair H σ D P Q)

include h in
theorem switch_cost (u v s c₀ : ℝ) :
    |(P v-P u)*defectFlux s c₀ u| ≤ H*switching u v* |c₀-s| := by
  rw [defectFlux,abs_mul,abs_mul,abs_abs,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold switching
  split
  · next hs =>
      rw [h.sign u v (decide_eq_decide.mp hs),sub_self,abs_zero,zero_mul,mul_zero]
  have hp := h.left u
  have hq := h.left v
  exact mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith [hp.2,hq.1],by linarith [hp.1,hq.2]⟩) (abs_nonneg _)

include h in
theorem decompose (κ s u v c₀ c₁ : ℝ) :
    priced κ Q s c₁ v - priced κ P s c₀ u =
    (1+κ*Q v)*(defectFlux s c₁ v-defectFlux s c₀ u) +
      κ*(σ*D v*defectFlux s c₀ u + (P v-P u)*defectFlux s c₀ u) := by
  unfold priced
  rw [← h.change v]
  ring

include h in
theorem bound {κ s u v c₀ c₁ E F : ℝ} (hκ : 0 ≤ κ) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hbase : defectFlux s c₁ v-defectFlux s c₀ u ≤ E-F) :
    priced κ Q s c₁ v - priced κ P s c₀ u ≤
    (1+κ*H)*E-F + κ*(σ*D v*defectFlux s c₀ u + H*switching u v* |c₀-s|) := by
  rw [h.decompose κ s u v c₀ c₁]
  apply add_le_add
  · have hw : 1 ≤ 1+κ*Q v := le_add_of_nonneg_right (mul_nonneg hκ (h.right v).1)
    refine (mul_le_mul_of_nonneg_left hbase (zero_le_one.trans hw)).trans ?_
    rw [mul_sub]
    exact sub_le_sub
      (mul_le_mul_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_left (h.right v).2 hκ) _) hE) (le_mul_of_one_le_left hF hw)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right ((le_abs_self _).trans (h.switch_cost u v s c₀)) _) hκ

include h in
theorem transverse {κ s u v c₀ c₁ g A B : ℝ}
    (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : |c₀-s| ≤ A) (hd : |c₁-c₀| ≤ B)
    (hd' : |c₁-s| ≤ A) (hgap : D v*(c₀-s) ≤ -g) :
    priced κ Q s c₁ v - priced κ P s c₀ u ≤
      (1+κ*H)*(|v-u| *A+ |u| *B) +
        κ*(H* |u-v| *A-σ* |u| *g) := by
  have hb : defectFlux s c₁ v - defectFlux s c₀ u ≤ (|v-u| *A+ |u| *B) - 0 := by
    rw [sub_zero,show defectFlux s c₁ v - defectFlux s c₀ u =
      (|v| -|u|)*(c₁-s)+ |u| *(c₁-c₀) by unfold defectFlux; ring]
    apply add_le_add
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_abs_sub_abs_le_abs_sub v u) hd' (abs_nonneg _) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) (abs_nonneg _)
  refine (h.bound hκ (by positivity) le_rfl hb).trans ?_
  rw [sub_zero]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hκ
  have hH := (h.left u).1.trans (h.left u).2
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left (switching_le u v) hH)
    hs (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hgap (mul_nonneg hσ (abs_nonneg u))
  unfold defectFlux
  linarith only [h₁,h₂]

end ReservePair

variable {G H : FrontHistory}
  {ι η : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  {γ X δ C δ' C' S : ℝ} {K : Set Point} {m m' k l : ℕ}
  (a : Run G ι γ X δ C S K m) (b : Run H η γ X δ' C' S K m')

theorem reservePair_left (hk : k ≤ G.N) (l : ℕ) (j : Fin (G.b k).m) (y : ℕ) (i : Fin 3) :
    ReservePair (a.total+b.total) (size ((G.b k).f j))
      (fun v => sideDelta true i v (family ((G.b k).f j)))
      (bank a b k l j.val y i) (bank a b k l (j.val+1) y i) :=
  ⟨bank_bounds a b _ _ _ _ _,bank_bounds a b _ _ _ _ _,
    fun _ _ h => bank_sign a b _ _ _ _ _ h,bank_left a b hk l j y i⟩

theorem reservePair_right (k : ℕ) (hl : l ≤ H.N) (x : ℕ) (j : Fin (H.b l).m) (i : Fin 3) :
    ReservePair (a.total+b.total) (size ((H.b l).f j))
      (fun v => sideDelta false i v (family ((H.b l).f j)))
      (bank a b k l x j.val i) (bank a b k l x (j.val+1) i) :=
  ⟨bank_bounds a b _ _ _ _ _,bank_bounds a b _ _ _ _ _,
    fun _ _ h => bank_sign a b _ _ _ _ _ h,bank_right a b k hl x j i⟩

end Glass.MixedGrid12
