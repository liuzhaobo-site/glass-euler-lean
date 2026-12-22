import TracePoint12
import TraceLax12
import SpatialLower12
import SliceAdmissible12

/-! §3. Admissibility via all smooth convex entropy pairs is equivalent
to the H¹-a.e. jump test for a local Euler weak solution. In particular
no BV jump decomposition is assumed for this equivalence. -/
open Set MeasureTheory Filter Metric
namespace Glass.JumpSign12

variable {γ L T ρ : ℝ} {p : State} {U : Path}

theorem admissible_iff_liu (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : Budget L T p ρ U) (hm : StripMeasurable L T U) (hw : Conservation γ L T U) :
    Admissible γ L T U ↔ LiuAE γ L T U := by
  refine ⟨fun h => admissible_liu_ae hg h hb,?_⟩
  intro hj
  have hl := conservation_timeLip hg hL hT hr hk hb hm hw
  apply admissible_of_slice hg hL hT hr hk hb hm hw
  intro ψ hd hc hs hn
  filter_upwards [point_sign_ae hg hr hk hm hb hl hj hd.continuous hn,
    ae_restrict_mem measurableSet_Ioo] with t hp ht
  exact spatial_lower hg hL hr hk (hb.2 t (Ioo_subset_Icc_self ht)) hd hc hs hp

theorem admissible_iff_liu_only (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : Budget L T p ρ U) (hm : StripMeasurable L T U) (hw : Conservation γ L T U) :
    Admissible γ L T U ↔ LiuOnly γ L T U :=
  (admissible_iff_liu hg hL hT hr hk hb hm hw).trans
    (liu_only_iff (conserved hr hk hb hm hw))

theorem admissible_iff_moving (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : Budget L T p ρ U) (hm : StripMeasurable L T U) (hw : Conservation γ L T U) :
    Admissible γ L T U ↔ MovingLiu γ L T U :=
  (admissible_iff_liu_only hg hL hT hr hk hb hm hw).trans
    (moving_iff (conserved hr hk hb hm hw))

theorem admissible_iff_lax (hg : 1 < γ) (hL : 0 < L) (hT : 0 < T)
    (hr : 0 < ρ) (hk : closedBall p ρ ⊆ {u | Physical γ u})
    (hb : Budget L T p ρ U) (hm : StripMeasurable L T U) (hw : Conservation γ L T U) :
    Admissible γ L T U ↔ LaxAE γ L T U :=
  (admissible_iff_liu_only hg hL hT hr hk hb hm hw).trans
    (lax_iff_liu hg (conserved hr hk hb hm hw)).symm

end Glass.JumpSign12
