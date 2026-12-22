import Next.EntropyHistory
import Next.AuxiliaryHistory
import Next.CubicLimit

open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Glass

/-- A stopped history at any resolution. The front rows are only read
up to N. The profiles record spatial entropy relative to a fixed tail. -/
structure EntropyRows where
  N : ℕ
  t : ℕ → ℝ
  m : ℕ → ℕ
  x : ∀ k, Fin (m k) → ℝ
  y : ∀ k, Fin (m k) → ℝ
  f : ∀ k, Fin (m k) → SliceFront
  S : ℕ → ℝ → ℝ

namespace EntropyRows

noncomputable def deposited (P : EntropyRows) (γ z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range P.N, ∑ i,
    (Ico (min (P.x k i) (P.y k i)) (max (P.x k i) (P.y k i))).indicator
      (fun _ => jump γ (P.f k i).shockMass) z

noncomputable def changeS (P : EntropyRows) (z : ℝ) := P.S P.N z - P.S 0 z

def Valid (P : EntropyRows) (γ T V B : ℝ) : Prop :=
  MonotoneOn P.t (Iic P.N) ∧ P.t P.N - P.t 0 ≤ T ∧
  (∀ k < P.N, ∀ i, (P.f k i).Moves (P.x k i) (P.y k i)) ∧
  (∀ k < P.N, P.S k =ᵐ[volume] entropyTail γ (P.x k) (P.f k)) ∧
  (∀ k < P.N, P.S (k+1) =ᵐ[volume] entropyTail γ (P.y k) (P.f k)) ∧
  (∀ k < P.N, (∑ i, (P.f k i).extra) ≤ B) ∧
  (∀ k < P.N, ∀ i, |P.x k i - P.y k i| ≤ V * (P.t (k+1) - P.t k))

theorem residual {P : EntropyRows} {γ T V B : ℝ} (h : P.Valid γ T V B)
    (hv : 0 ≤ V) (hb : 0 ≤ B) :
    Integrable (P.changeS - P.deposited γ) (dx 1) ∧
    (∫ z, |P.changeS z - P.deposited γ z| ∂dx 1) ≤ V*B*T := by
  obtain ⟨ht,hT,hm,hx,hy,hb',hd⟩ := h
  have he := entropy_history γ P.N P.m P.x P.y P.f P.S hm hx hy
  let E := fun z => ∑ k ∈ Finset.range P.N,
    auxiliaryGain (fun i => (P.f k i).errorS) (P.x k) (P.y k) z
  have ha : P.changeS - P.deposited γ =ᵐ[dx 1] E := by
    unfold dx
    apply ae_restrict_of_ae
    filter_upwards [he] with z hz
    change P.changeS z - P.deposited γ z = E z
    change P.changeS z = P.deposited γ z + E z at hz
    rw [hz,add_sub_cancel_left]
  obtain ⟨hi,hh⟩ := auxiliary_history P.N P.t P.m P.x P.y P.f ht hv hb' hd
  refine ⟨hi.congr ha.symm,le_trans (le_of_eq (integral_congr_ae ?_))
    (hh.trans (mul_le_mul_of_nonneg_left hT (mul_nonneg hv hb)))⟩
  filter_upwards [ha] with z hz
  exact congrArg abs hz

end EntropyRows
end Glass

