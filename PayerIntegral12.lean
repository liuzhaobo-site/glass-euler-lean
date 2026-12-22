import PayerWeight12
noncomputable section
open Set Real MeasureTheory Filter Glass.New12
open scoped Matrix.Norms.Operator Classical Topology
namespace Glass.Reverse12.Weighted
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

variable {κ ν : Type} [Fintype κ] [Fintype ν]
    {H γ V T w s t x h B : ℝ} {L N n : ℕ} {F : MeshRun (Fin L) κ ν N n H} {S : Finset κ}
    {H₀ φ : ℝ → ℝ} {r : Fin (10*N) ≃ ν} {y c : ν → ℝ} {τ : κ → ℝ} {p : State}


variable {J : Finset (Fin L)} {M : Schedule H N S J}

namespace RateMap


variable {a b δ : ℝ}





variable {m : ℕ} {z : ℕ → ℝ} {P : ℝ → ℕ → ℝ} {hm : 0 < m}




def debit (F : MeshRun (Fin L) κ ν N n H) (l : Fin L) (s : ℝ) :=
  ∫ x, max (-(F.P s x).rate (la l)) 0

def weightedDebit (hm : 0 < m) (z : ℕ → ℝ) (P : ℝ → ℕ → ℝ)
    (F : MeshRun (Fin L) κ ν N n H) (l : Fin L) (s : ℝ) :=
  payerWeight hm z P (F.a.X l s) s * debit F l s

theorem debit_nonneg (F : MeshRun (Fin L) κ ν N n H) (l : Fin L) (s : ℝ) : 0 ≤ debit F l s :=
  integral_nonneg fun _ => le_max_right _ _

theorem weightedDebit_nonneg (hm : 0 < m) (z : ℕ → ℝ) (P : ℝ → ℕ → ℝ)
    (F : MeshRun (Fin L) κ ν N n H) (l : Fin L) (s : ℝ) : 0 ≤ weightedDebit hm z P F l s :=
  mul_nonneg (payer_nonneg _ _ _ _ _) (debit_nonneg _ _ _)

theorem weightedDebit_integrable (hm : 0 < m) (z : ℕ → ℝ) (hp : Listed F m P)
    (sp : Spend F.a F.d F.k F.P h T) (l : Fin L) :
    IntegrableOn (weightedDebit hm z P F l) (Icc (0:ℝ) H) := by
  have hi : Integrable (fun t : ℝ × ℝ => max (-(F.P t.1 t.2).rate (la l)) 0)
      ((volume.restrict (Icc 0 H)).prod volume) :=
    (sp.rate (la l)).neg.sup (integrable_zero _ _ _)
  have hd : IntegrableOn (debit F l) (Icc (0:ℝ) H) := hi.integral_prod_left
  apply hd.integrable.bdd_mul (c := (m:ℝ)^8)
    ((payer_cont hm z hp l).aestronglyMeasurable measurableSet_Icc)
  exact Eventually.of_forall fun t => by
    simp only [Real.norm_eq_abs,abs_of_nonneg (payer_nonneg hm z P _ _)]
    exact (theta_weight (Y := P t) hm z (F.a.X l t)).2

theorem backwardDebit (hm : 0 < m) (z : ℕ → ℝ) (hp : Listed F m P)
    (sp : Spend F.a F.d F.k F.P h T) (shape : Shapes F.a F.d F.k y φ w)
    {l : Fin L} (ht : t ∈ Icc (0:ℝ) H)
    (he : F.a.m l t = max (-(∫ s in t..H, spaceRate F.P (la l) s)) 0) :
    payerWeight hm z P (F.a.X l t) t * F.a.m l t ≤
      ∫ s in Icc 0 H, weightedDebit hm z P F l s := by
  have hsub : Icc t H ⊆ Icc (0:ℝ) H := Icc_subset_Icc_left ht.1
  have hi := weightedDebit_integrable hm z hp sp l
  have hpos : 0 ≤ᵐ[volume.restrict (Icc 0 H)] weightedDebit hm z P F l :=
    Eventually.of_forall (weightedDebit_nonneg hm z P F l)
  refine le_trans ?_ (setIntegral_mono_set hi hpos hsub.eventuallySubset)
  let c := payerWeight hm z P (F.a.X l t) t
  have hc : 0 ≤ c := payer_nonneg _ _ _ _ _
  rw [he,mul_max_of_nonneg _ _ hc,mul_zero,intervalIntegral.integral_of_le ht.2,
    ← integral_Icc_eq_integral_Ioc,← integral_neg,← integral_const_mul]
  apply max_le _ (integral_nonneg (weightedDebit_nonneg hm z P F l))
  have hx : IntegrableOn (spaceRate F.P (la l)) (Icc t H) :=
    (sp.ba.1 l).mono_set hsub
  refine integral_mono_ae (hx.integrable.neg.const_mul c) (hi.mono_set hsub) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hsub sp.rate_slices] with s hs hslice
  have hu : -(spaceRate F.P (la l) s) ≤ debit F l s := by
    rw [spaceRate,← integral_neg]
    exact integral_mono (hslice (la l)).neg
      ((hslice (la l)).neg.sup (integrable_zero _ _ _)) fun _ => le_max_left _ _
  exact (mul_le_mul_of_nonneg_left hu hc).trans
    (mul_le_mul_of_nonneg_right (payer_mono hm z hp shape l ht (hsub hs) hs.1)
      (debit_nonneg F l s))




end RateMap
end Glass.Reverse12.Weighted

