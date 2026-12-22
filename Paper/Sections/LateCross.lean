import Paper.Sections.LateTargets

/-! §9.1. A transverse estimate linear in the remaining generation budget.
Keep only the labels prescribed by the later generations. -/
noncomputable section
open Set
open scoped Classical
namespace Glass

namespace TrialBand
variable {ι κ : Type} {i j : SpeedBand} {H : ℝ}
    (a : TrialBand ι i H) (d : TrialBand κ j H)

def subBand (T : Finset ι) : TrialBand (↥T) i H where
  X l := a.X l
  m l := a.m l
  φ l := a.φ l
  A l := a.A l
  lip l := a.lip l
  speed l := a.speed l
  cont l := a.cont l
  pos l := a.pos l
  shape l := a.shape l
  compact l := a.compact l
  nonneg l := a.nonneg l
  prob l := a.prob l

theorem subBand_density (T : Finset ι) (s x : ℝ) :
    bandDensity (a.subBand T).X (a.subBand T).m (a.subBand T).φ s x =
    ∑ l ∈ T, a.labelDensity s x l :=
  (Finset.sum_subtype T (fun _ => Iff.rfl) (a.labelDensity s x)).symm

theorem cross_product [Fintype ι] [Fintype κ] (hne : i ≠ j) (hH : 0 ≤ H) :
    a.cross d H ≤ a.total H * (d.total H / (1/2)) := by
  have ht := right_mem_Icc.mpr hH
  exact interaction_bound (M := fun l => runningMass (a.m l) H)
    (P := fun l => runningMass (d.m l) H) hH (by norm_num : (0:ℝ) < 1/2)
    (fun l => (a.lip l).continuousOn) (fun i => (d.lip i).continuousOn)
    a.cont d.cont (fun l => (a.running ht l).1) (fun i => (d.running ht i).1)
    (fun l => (a.running ht l).2)
    (fun i t h => ⟨d.pos i t h,(d.running ht i).2 t h⟩)
    a.shape a.compact a.nonneg a.prob d.shape d.nonneg d.prob
    (fun l i => gap_of_bands hne (a.lip l) (d.lip i) (a.speed l) (d.speed i))
end TrialBand

variable {H b c V : ℝ} {ι κ ν : Type} [Fintype κ] [Fintype ν]
    {N n : ℕ} {J : Finset ι} {tag : CellTag ι N n}
    {F : MeshRun ι κ ν N n H} {z : Slot J (n+1) (Fin (10*N))}

def lateSet (tag : CellTag ι N n) (j : ℕ) :=
  ((Finset.univ.filter (fun k : Fin (n+1) => j ≤ k.val)) ×ˢ
    (Finset.univ : Finset (Fin (10*N)))).image (Function.uncurry tag)

theorem TrialRun.Seeded.late_cross (hi : F.Seeded J z tag) (hz : F.update J c b = z)
    (hH : 0 ≤ H) (hb : 0 < b) (hc : 0 < c)
    (hm : ∀ l s t, s ∈ Icc 0 H → t ∈ Icc 0 H → s ≤ t → F.a.m l t ≤ 2*F.a.m l s)
    (hd : F.d.total H ≤ 2*V) (j : ℕ) :
    (F.a.subBand (lateSet tag j)).cross F.d H ≤ 16*V*generationMass c b j := by
  let a := F.a.subBand (lateSet tag j)
  have ht := right_mem_Icc.mpr hH
  have h₀ := left_mem_Icc.mpr hH
  have htot : a.total H ≤ 4 * generationMass c b j := by
    have hinit : ∑ l ∈ lateSet tag j, F.a.m l 0 ≤ 2 * generationMass c b j := by
      rw [lateSet,Finset.sum_image hi.distinct.injOn,Finset.sum_product]
      exact hi.late_initial hz hc hb j
    rw [Finset.sum_subtype _ (fun _ => Iff.rfl) (fun l => F.a.m l 0)] at hinit
    calc
      _ ≤ ∑ l : ↥(lateSet tag j), 2*F.a.m l 0 := by
        refine Finset.sum_le_sum fun l _ => ?_
        obtain ⟨t,ht',he,_⟩ := runningMass_attains (F.a.cont l) ht
        exact he.trans_le (hm l 0 t h₀ ht' ht'.1)
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith
  exact (a.cross_product F.d (fun h => by cases h) hH).trans
    ((mul_le_mul htot (div_le_div_of_nonneg_right hd (by norm_num))
      (div_nonneg (F.d.nonneg_total ht) (by norm_num))
      ((a.nonneg_total ht).trans htot)).trans_eq (by ring))

end Glass
