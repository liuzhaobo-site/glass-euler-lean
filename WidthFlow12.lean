import Completion12

/-! Independence of the support bound. Enlarging the launch window
does not change the limiting Cauchy operator on its smaller domain. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace Glass.Cauchy12
open New12 Initial12 Evolution12
variable {γ X Y H T r : ℝ} {K : Set Point} {f : Data}

theorem widen {δ B : ℝ} {U : Path} (hu : Actual γ X H δ B K U) (hXY : X ≤ Y) :
    Actual γ Y H δ B K U := by
  obtain ⟨G,ι,fi,de,C,M,m,a,ha,hm,hU⟩ := hu
  let b : Run G ι γ Y δ C 2 K m := {a with
    window := fun i hi hr => Icc_subset_Icc le_rfl hXY (a.window i hi hr) }
  exact ⟨G,ι,fi,de,C,M,m,b,ha,hm,hU⟩

def Fragment.wider (a : Fragment γ X H K r f) (hXY : X ≤ Y) :
    Fragment γ Y H K r f := {a with actual := fun n => widen (a.actual n) hXY}

theorem Domain.wider (hf : Domain γ X H K r f) (hXY : X ≤ Y) :
    Domain γ Y H K r f := ⟨hf.1,hf.2.map (fun a => a.wider hXY)⟩

theorem op_wider (hT : 0 < T) (h : MixedGrid12.Later γ H K T)
    (hf : Domain γ X H K r f) (hXY : X ≤ Y) :
    op γ X H K r f = op γ Y H K r f := by
  obtain ⟨a⟩ := hf.2
  have hr := right_mem_Icc.mpr hf.1
  exact tendsto_nhds_unique (a.tendsto hT h hr) ((a.wider hXY).tendsto hT h hr)

theorem op_agree (hT : 0 < T) (h : MixedGrid12.Later γ H K T)
    (hf : Domain γ X H K r f) (hg : Domain γ Y H K r f) :
    op γ X H K r f = op γ Y H K r f :=
  (op_wider hT h hf (le_max_left X Y)).trans (op_wider hT h hg (le_max_right X Y)).symm

end Glass.Cauchy12
