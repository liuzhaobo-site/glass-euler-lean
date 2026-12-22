import Next.TrackedSlice
import Next.TerminalFlight
import Next.SolverMass

open Finset Set
namespace Glass

/-- Terminal acoustic bound from local solver charges and displacements,
including an arbitrary final free segment and no binary events. -/
theorem terminal_slice {γ : ℝ} {K : Set (ℝ × ℝ × ℝ)} (hg : 1 < γ) (hK : IsCompact K) :
    ∃ ε C D : ℝ, 0 < ε ∧ 0 < C ∧ 0 < D ∧ ∃ solve : (ℝ × ℝ × ℝ) → WaveEvent → WaveEvent.Result,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {L R : ℕ → Finset ι}
      (H : MeetingOrder ι N L R) (w : ι → ℝ) (p : ℕ → ℝ × ℝ × ℝ) (b : ℕ → WaveEvent),
    (∀ i, 0 ≤ w i) → H.stock w 0 ≤ ε →
    (∀ k < N, p k ∈ K ∧ (L k).Nonempty ∧ (R k).Nonempty ∧
      (b k).leftSize ≤ ∑ i ∈ L k, w i ∧ (b k).rightSize ≤ ∑ i ∈ R k, w i ∧
      (∑ i ∈ Finset.univ.filter (fun i => H.born i = k+1), w i) ≤
        WaveEvent.charge (solve (p k) (b k)) (b k)) →
    ∀ {V : ℝ}, H.stock w 0 ≤ V → V ≤ 1 →
    ∀ {n m : ℕ}, n ≤ N → ∀ (t : ℕ → ℝ) (X v : ℕ → ℕ → ℝ) (Y : ℕ → ℝ) (f : Fin m → SliceFront)
    (u : ℕ → ℝ × ℝ × ℝ), Monotone (fun j : Fin m => Y j.val) →
    (∀ i, (f i).deltaState γ = u (i.val+1) - u i.val) → u m = u 0 →
    (∀ i, (f i).Small γ V) →
    (∀ j, |(f j).left| ≤ ∑ i ∈ H.activeAt n j.val 0, w i) →
    (∀ j, |(f j).right| ≤ ∑ i ∈ H.activeAt n j.val 2, w i) →
    (∀ j, (f j).extra ≤ ∑ i ∈ H.activeAt n j.val 3, w i) →
    (∀ i, H.family i = 3 → 0 < H.born i) →
    ∀ {a r : ℝ}, r-a ≤ 2 →
    MonotoneOn t (Set.Iic n) → t 0 = 0 → t n ≤ 4 →
    (∀ i, H.born i = 0 → 0 < H.died i → X 0 (H.pos 0 i) ∈ Set.Icc a r) →
    (∀ k < N, ∀ i, H.born i ≤ k → k+1 < H.died i →
      X (k+1) (H.pos (k+1) i) = X k (H.pos k i) + (t (k+1)-t k)*v k (H.pos k i)) →
    (∀ k ≤ n, ∀ i, H.born i ≤ k → k < H.died i →
      (H.family i = 0 → v k (H.pos k i) < -(1/2)) ∧
      (H.family i = 2 → 1/2 < v k (H.pos k i))) →
    (∀ i, H.born i ≤ n → n < H.died i →
      Y (H.pos n i) = X n (H.pos n i) + (4-t n)*v n (H.pos n i)) →
    (∀ k < N, WaveEvent.Solves γ C (p k) (b k) (solve (p k) (b k))) ∧
    (let x := fun j : Fin m => Y j.val
     let U := fun y => let j := (univ.filter fun i => x i ≤ y).card
                       acousticPair ((u j).1-(u 0).1,(u j).2.1-(u 0).2.1)
     (⨆ y ∈ Set.Icc a r, ENNReal.ofReal ‖U y‖) + eVariationOn U (Set.Icc a r) ≤
       ENNReal.ofReal (D*((4+8*C)*H.moving w 0)*V)) := by
  obtain ⟨ε,C,hε,hC,solve,hs⟩ := solver_mass hg hK
  obtain ⟨D,hD,hd⟩ := MeetingOrder.tracked_slice hg
  refine ⟨min ε (1/(8*C)),C,D,by positivity,hC,hD,solve,?_⟩
  intro ι _ _ N L R H w p b hw he h V hv hv' n m hn t X v Y f u hx hu ht hf
    hl hr he' hz a r hab hmono h₀ h₄ hinit hstep hspeed hend
  obtain ⟨hε',hc⟩ := le_min_iff.mp he
  have hc' := (le_div_iff₀' (by positivity : 0 < 8*C)).mp hc
  have Hs := (hs H w p b hw hε' h).1
  obtain ⟨h₁,h₂⟩ := H.terminal_flight hn t X v hmono h₀ h₄ hinit hstep hspeed Y hend
  refine ⟨Hs, hd H w hw hC.le hc' ?_ hv hv' hn (fun j => Y j.val) f u hx hu ht hf
    hl hr he' hz hab (fun j => h₁ j.val) (fun j => h₂ j.val)⟩
  intro k hk
  obtain ⟨_,_,_,hl',hr',hb⟩ := h k hk
  exact hb.trans ((Hs k hk).2.2.2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hl' hC.le) hr'
      (b k).sizes.2 (mul_nonneg hC.le ((b k).sizes.1.trans hl'))))

end Glass

