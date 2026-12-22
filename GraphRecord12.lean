import GraphLedger12

/-! Entropy accounting on a transverse graph. The spatial scale L of the
observation window is independent of the support bound X at launch. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace Glass.Evolution12.Run.Graph
open New12
open Slant (Steps contact)
variable {G : FrontHistory} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ κ X L δ C S D A V M B : ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
  {r : Run G ι γ X δ C S K m} {u : Path} {p : State} {Γ : ℝ → ℝ}
variable (Z : Stops G γ Γ)

namespace Stops
theorem gain_step (hg : 1 < γ) (hk₀ : 0 < κ) (h : Secants G Γ κ)
    (he : G.Evolves γ δ M B S K p u) {x : ℝ} 
    {k : ℕ} (hk : k ≤ G.N) :
    entropyTail γ (Z.finish k) (G.b k).f x - (entropy γ (u (G.t k) x)-entropy γ p) =
    entropy γ (u (min (G.t (k+1)) (Γ x)) x) -
      entropy γ (u (min (G.t k) (Γ x)) x) := by
  let t := max (G.t k) (min (G.t (k+1)) (Γ x))
  have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
    (mem_Iic.mpr (by omega)) (by omega)
  have hm : t ∈ Icc (G.t k) (G.t (k+1)) :=
    ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩
  have hz : entropyTail γ (Z.finish k) (G.b k).f x =
      entropyTail γ (slabPos (G.b k) t) (G.b k).f x := by
    unfold entropyTail leftTailSum
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Z.test hk₀ h hk i x,t]
  rw [hz,tail hg he hk hm]
  rcases le_total (G.t k) (Γ x) with h'|h'
  · rw [show t = min (G.t (k+1)) (Γ x) from max_eq_right (le_min ht h'),
      min_eq_left h']
    ring
  rw [min_eq_right h',min_eq_right (h'.trans ht),
    show t = G.t k from max_eq_left ((min_le_right _ _).trans h'),sub_self,sub_self]

theorem gain (hg : 1 < γ) (hk₀ : 0 < κ) (h : Secants G Γ κ)
    (he : G.Evolves γ δ M B S K p u) (hΓ : ∀ x, Γ x ∈ Icc 0 8) :
    ∀ᵐ y ∂dx 1, (Z.rows L p u).changeS y =
      entropy γ (graphTrace Γ u (L*y)) - entropy γ (u 0 (L*y)) := by
  filter_upwards with y
  let x := L*y
  have hz (k : ℕ) (hk : k ≤ G.N+1) :
      (Z.rows L p u).S k y = entropy γ (u (min (G.t k) (Γ x)) x)-entropy γ p := by
    induction k with
    | zero =>
      have h₀ : G.t 0 ≤ Γ x := by linarith [he.2.2.1,(hΓ x).1]
      have hz₀ : (Z.frozen 0).value x = 0 := by
        change (∑ i : Fin 0, if (Fin.elim0 i : ℝ) ≤ x then (Fin.elim0 i : ℝ) else 0) = 0
        simp
      change _ + (Z.frozen 0).value x = _
      rw [hz₀,add_zero,min_eq_left h₀]
    | succ k ih =>
      have h₁ := ih (by omega)
      have ht : G.t k ≤ G.t (k+1) := he.2.1 (mem_Iic.mpr (by omega))
        (mem_Iic.mpr (by omega)) (by omega)
      change entropy γ (u (G.t k) x) - entropy γ p + (Z.frozen k).value x = _ at h₁
      change entropy γ (u (G.t (k+1)) x) - entropy γ p + (Z.frozen (k+1)).value x = _
      rw [Z.frozen_succ,tail hg he (Nat.le_of_succ_le_succ hk) ⟨ht,le_rfl⟩]
      linarith only [h₁,Z.gain_step hg hk₀ h he (x := x) (Nat.le_of_succ_le_succ hk)]
  have h₁ : Γ x ≤ G.t (G.N+1) := by linarith [he.2.2.2.1,(hΓ x).2]
  have h₀ : G.t 0 ≤ Γ x := by linarith [he.2.2.1,(hΓ x).1]
  change (Z.rows L p u).S (G.N+1) y - (Z.rows L p u).S 0 y = _
  rw [hz _ le_rfl,hz 0 (Nat.zero_le _),min_eq_left h₀,min_eq_right h₁,
    he.2.2.1,graphTrace]
  change _ = entropy γ (u (Γ x) x) - entropy γ (u 0 x)
  ring

def group (r : Run G ι γ X δ C S K m) (d : Bool) (k : ℕ) :
    Fin ((G.b k).m+(Z.frozen k).n) → Finset ι :=
  Fin.append (fun i => if alive G γ Γ k i then r.selected d k i else ∅) (fun _ => ∅)

def labels (L : ℝ) (r : Run G ι γ X δ C S K m) (p : State) (u : Path)
    (d : Bool) (e : (Z.rows L p u).Edge) : Finset ι := Z.group r d e.1.val e.2

theorem masses (L : ℝ) (r : Run G ι γ X δ C S K m) (p : State) (u : Path)
    (d : Bool) (e : (Z.rows L p u).Edge) :
    (Z.rows L p u).linkMass d e = ∑ l ∈ Z.labels L r p u d e, r.w l := by
  rcases e with ⟨⟨k,hk⟩,i⟩
  change k < G.N+1 at hk
  change Fin ((G.b k).m+(Z.frozen k).n) at i
  change FrontHistory.directedShock (Z.entry k i) d = ∑ l ∈ Z.group r d k i, r.w l
  cases i using Fin.addCases with
  | left j =>
    simp only [entry,group,Fin.append_left,update]
    split
    · exact r.shock_labels.1 d k (Nat.le_of_lt_succ hk) j
    · simp
  | right j => simp [entry,group]

theorem carries (L : ℝ) (r : Run G ι γ X δ C S K m) (p : State) (u : Path) :
    (Z.rows L p u).Carries r.tr.order (Z.labels L r p u) := by
  refine ⟨le_rfl,?_,?_⟩
  · rintro d ⟨⟨k,hk⟩,i⟩ l hl
    change k < G.N+1 at hk
    change Fin ((G.b k).m+(Z.frozen k).n) at i
    change l ∈ Z.group r d k i at hl
    cases i using Fin.addCases with
    | left j =>
      simp only [group,Fin.append_left] at hl
      split at hl
      · exact r.shock_labels.2.1 d k (Nat.le_of_lt_succ hk) j l hl
      · simp at hl
    | right j => simp [group] at hl
  · rintro d ⟨⟨k,hk⟩,i⟩ l hl hb
    change k < G.N+1 at hk
    change Fin ((G.b k).m+(Z.frozen k).n) at i
    change l ∈ Z.group r d k i at hl
    change r.tr.order.born l ≠ k at hb
    cases i using Fin.addCases with
    | right j => simp [group] at hl
    | left j =>
      simp only [group,Fin.append_left] at hl
      by_cases ha : alive G γ Γ k j
      · rw [ite_eq_left ha] at hl
        cases k with
        | zero =>
          exact (hb (Nat.eq_zero_of_le_zero (r.shock_labels.2.1 d 0 (Nat.zero_le _) j l hl).1)).elim
        | succ k =>
          obtain ⟨q,hq,hl'⟩ := r.shock_labels.2.2 d k (by omega) j l hl hb
          have hq' : G.t (k+1) ≤ Γ (slabPos (G.b k) (G.t (k+1)) q) := by
            rw [hq]
            exact ha
          obtain ⟨h₀,h₁⟩ := Z.late k (by omega) q hq'
          refine ⟨⟨⟨k,show k < G.N+1 by omega⟩,q.castAdd (Z.frozen k).n⟩,rfl,?_,?_⟩
          · change Z.join k (Z.finish k) (q.castAdd _) / L =
              Z.join (k+1) (slabPos (G.b (k+1)) (G.t (k+1))) (j.castAdd _) / L
            simp only [join,Fin.append_left,finish,h₁,hq]
          · change l ∈ Z.group r d k (q.castAdd _)
            simpa only [group,Fin.append_left,ite_eq_left h₀] using hl'
      · simp [ha] at hl
end Stops


theorem recorded (hg : 1 < γ) (hS : 0 ≤ S) (hL : 0 < L)
    (hk₀ : 0 < κ) (h : Slope G Γ κ) (hc : Continuous Γ)
    (hΓ : ∀ x, Γ x ∈ Icc 0 8)
    (he : G.Evolves γ δ M B S K p u) (hm : r.tr.order.moving r.w G.N ≤ A) :
    RecordedGain γ L A 8 (S/L) B (u 0) (graphTrace Γ u) := by
  obtain ⟨Z⟩ := stops r hk₀ h.secants hc
  exact carrier_gain r.w r.nonneg (Z.carries L r p u) (Z.masses L r p u)
    hm (Z.valid_rows hg hS hL he) (Z.gain hg hk₀ h.secants he hΓ)

end Glass.Evolution12.Run.Graph
