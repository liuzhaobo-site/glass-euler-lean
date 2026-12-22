import Paper.Sections.PaidRadius
import Paper.Sections.TrialEntropyWeak

/-! §9.2. Measurability of the half-bracket radius, with the Borel
structure of the same operator norm as in the projection. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Operator
namespace Glass
attribute [local instance] gasMatrixOpTopology
set_option backward.isDefEq.respectTransparency false

variable {ι κ ν : Type} {H : ℝ}

theorem TrialBand.labelDensity_measurable {i : SpeedBand} (a : TrialBand ι i H)
    (l : ι) (hX : Measurable (a.X l)) (hm : Measurable (a.m l)) :
    Measurable (fun z : ℝ × ℝ => a.labelDensity z.1 z.2 l) :=
  (hm.comp measurable_fst).mul ((a.shape l).measurable.comp
    (measurable_snd.sub (hX.comp measurable_fst)))

theorem bandsQ_measurable (a : TrialBand ι .a H) (d : TrialBand κ .d H)
    (k : TrialBand ν .k H)
    (ha : ∀ l, Measurable (a.X l)) (hma : ∀ l, Measurable (a.m l))
    (hd : ∀ i, Measurable (d.X i)) (hmd : ∀ i, Measurable (d.m i))
    (hk : ∀ r, Measurable (k.X r)) (hmk : ∀ r, Measurable (k.m r)) :
    ∀ l, Measurable (fun z : ℝ × ℝ => bandsQ a d k z.1 l z.2) := by
  rintro ((l|i)|r)
  · exact a.labelDensity_measurable l (ha l) (hma l)
  · exact d.labelDensity_measurable i (hd i) (hmd i)
  · exact k.labelDensity_measurable r (hk r) (hmk r)

local instance : MeasurableSpace GasMatrix := borel GasMatrix
local instance : BorelSpace GasMatrix := ⟨rfl⟩

theorem paidRadius_measurable [Fintype ι] [Fintype κ] [Fintype ν] {N n : ℕ}
    (γ : ℝ) (F : MeshRun ι κ ν N n H) (r : Fin (10*N) → ν)
    (hz : Measurable (Function.uncurry (trialZ γ F.U)))
    (hq : ∀ l, Measurable (fun z : ℝ × ℝ => bandsQ F.a F.d F.k z.1 l z.2))
    (hv : ∀ l, Measurable (fun t => F.v t l))
    (hR : ∀ l, Measurable (fun t => F.R t l)) :
    ∀ u l, Measurable (fun z : ℝ × ℝ => paidRadius γ F r u l z.1 z.2) := by
  intro u l
  have he : Continuous (fun Z : GasMatrix => Z 0 0) := continuous_id.matrix_elem 0 0
  have hm := he.measurable.comp hz
  have cv (i) : Measurable (fun z : ℝ × ℝ => F.v z.1 i) := (hv i).comp measurable_fst
  have cr (i) : Measurable (fun z : ℝ × ℝ => F.R z.1 i) := (hR i).comp measurable_fst
  have hs := ((hm.mul ((cv (la l)).sub (cv (lk (r u))))).mul (hq (la l))).mul (hq (lk (r u)))
  have hb := ((cr (la l)).mul (cr (lk (r u)))).sub ((cr (lk (r u))).mul (cr (la l)))
  exact (hs.smul hb).norm.div_const 2

end Glass
