import SoundField12
import Merge12
import Visit12
open Set Real MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {γ δ ε D C L V η r c b H : ℝ} {K : Set Point} {n m k : ℕ}
  {d : TrainData n c b} {W U : Path} {M F : ℝ → ℝ}
  {s : Fin n → ℝ} {Y : Fin n → ℝ → ℝ} {G : ℝ → ℝ → ℝ}

theorem thaw (h : Markers b (Launch12.edges n) (freeze F) G s Y) :
    Markers b (Launch12.edges n) F G s Y := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro i
  have e := h.2.2.2 i
  have hi := Ioo_subset_Icc_self e.1
  refine ⟨e.1,(freeze_eq F hi).symm.trans e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,?_⟩
  intro t ht
  have q := e.2.2.2.2.2 t ht
  rwa [freeze_eq F ⟨ht.1,ht.2.trans hi.2⟩] at q

theorem marker_window (h : Markers b (Launch12.edges n) F G s Y) (hm : MainMotion γ b r F)
    (hz : F 0 = 0) (hb : 0 < b) (hb' : b ≤ 1/1024) (i : Fin n) :
    ∀ t ∈ Icc 0 (s i), 0 ≤ Y i t+3-width n b ∧ Y i t+3 < 6 := by
  intro t ht
  have hi := h.2.2.2 i
  have hs := Ioo_subset_Icc_self hi.1
  have hw := (mesh_margin n hb hb' hs).1
  have hf := hm.coarse 0 ⟨le_rfl,by norm_num⟩ t
    ⟨ht.1,ht.2.trans (hs.2.trans (by norm_num))⟩ ht.1
  rw [hz] at hf
  have hh := hi.2.2.2.2.2 t ht
  constructor
  · linarith only [hw,hf.1,hh.2.2,ht.1]
  have hn := mul_nonneg (by positivity : 0 ≤ b/16) (sub_nonneg.mpr ht.2)
  linarith only [hf.2,hh.1,hn,ht.2,hs.2]

end Glass.TrainMesh12

namespace Glass.TrainMesh12.Passage
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {γ δ ε D C L V η r c b H : ℝ} {K : Set Point} {n m k : ℕ}
  {d : TrainData n c b} {W U : Path} {M F : ℝ → ℝ}
  {s : Fin n → ℝ} {Y : Fin n → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
  (a : Passage d K γ δ ε C L V η r m U M)

theorem local_from_average (Hbox : Box γ D ε K)
    (hm : (D+1)*(2*mass a.a) ≤ D*ε) (hs : 2*mass a.a ≤ 1/2)
    (hcost : rearCost C (a.x.b 0) a.q.main.val ≤ r) (hc : ClosingBand γ D b r)
    (hb : 0 < b) (hb' : b ≤ 1/1024) (hη : η ≤ width n b)
    (cut : a.x.Cut k) (A : a.p.walk.Marks k)
    (hmark : Markers b (Launch12.edges n) F G s Y) (hoff : ∀ i, d.z i = -Y i 0)
    (hbound : ∀ t ∈ Icc (0:ℝ) (4/3), ∀ᵐ y, |G t y| ≤ H)
    (hF : MainMotion γ b r F) (hF₀ : F 0 = 0)
    (hκ : ∀ t ∈ Icc (0:ℝ) 2, |M t-3 - F t| ≤ width n b)
    (ha : ∀ i, ∀ᵐ t ∂volume.restrict (Icc 0 (s i)), ∀ l ≤ a.x.n,
      t ∈ Ioo (a.x.t l) (a.x.t (l+1)) →
      |deriv (fun u => Y i u+3) t -
        (∫ y in (Y i t+3-width n b)..(Y i t+3), rowSound γ (a.x.b l) t y)/width n b| ≤ width n b)
    (hsmall : 2*(D+1)*(mass (a.x.b 0) + 8*C*StartRow12.acoustic (a.x.b 0)*mass (a.x.b 0)) ≤ 1/16) :
    a.Local A := by
  apply a.local_of_absorbed A Hbox hcost hc hb cut
  intro i hi
  have h := a.absorption Hbox hm hs hcost hc hb hb' hη cut.index cut.last A i hi
    hmark (hoff i) hbound hF hF₀ hκ (ha i)
  have e : center i = Launch12.edges n i := by
    unfold center Launch12.edges
    push_cast
    rfl
  rw [e]
  apply h
  intro Z T hT hz hZ hY
  exact a.p.walk.visit_bound a.p.selected a.p.coeff.le a.small Hbox.lip.1.le hT hsmall hz hZ hY

end Glass.TrainMesh12.Passage

namespace Glass.TrainMesh12
open New12 Initial12 Interaction12 Evolution12 Walk12 Walk12.Chain Launch12
variable {γ ε D C L V r c b H : ℝ} {K : Set Point} {n : ℕ}
  {d : TrainData n c b} {W U : Path} {F : ℝ → ℝ}
  {s : Fin n → ℝ} {Y : Fin n → ℝ → ℝ}
  {Z : ℕ → Path} {X : ℕ → ℝ → ℝ} {k : ℕ → ℕ}

theorem eventual_local (Hbox : Box γ D ε K) (hK : IsCompact K)
    (hw : Admissible γ 6 8 W) (hi : ∀ t ∈ Icc (0:ℝ) 2, Integrable (W t) (dx 6))
    (hb : 0 < b) (hb' : b ≤ 1/1024) (hc : ClosingBand γ D b r)
    (hF : MainMotion γ b r F) (hF₀ : F 0 = 0)
    (he : ∀ t ∈ Icc (0:ℝ) 2, SliceEq 6 (U t) (W t))
    (hmark : Markers b (Launch12.edges n) F (profileField γ U) s Y)
    (hoff : ∀ i, d.z i = -Y i 0)
    (hbound : ∀ t ∈ Icc (0:ℝ) (4/3), ∀ᵐ y, |profileField γ U t y| ≤ H)
    (hk : StrictMono k)
    (hpass : ∀ m, Nonempty (Passage d K γ (r*mesh m) ε C L V (mesh m/2) r m (Z m) (X m)))
    (hlim : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 8, l1 6 (Z (k j) t) (W t) < ζ)
    (hx : TendstoUniformlyOn (fun j t => X (k j) t-3) F atTop (Icc (0:ℝ) 2))
    (hmass : ∀ m (a : Passage d K γ (r*mesh m) ε C L V (mesh m/2) r m (Z m) (X m)),
      (D+1)*(2*mass a.a) ≤ D*ε ∧ 2*mass a.a ≤ 1/2 ∧
      rearCost C (a.x.b 0) a.q.main.val ≤ r ∧
      2*(D+1)*(mass (a.x.b 0) + 8*C*StartRow12.acoustic (a.x.b 0)*mass (a.x.b 0)) ≤ 1/16) :
    ∀ᶠ j in atTop, ∃ a : Passage d K γ (r*mesh (k j)) ε C L V (mesh (k j)/2) r (k j) (Z (k j)) (X (k j)),
      ∃ l, a.x.Cut l ∧ ∃ A : a.p.walk.Marks l, a.Local A := by
  have hν : 0 < width n b := by unfold width; positivity
  have ht : Tendsto (fun j => mesh (k j)/2) atTop (𝓝 0) := by
    unfold mesh
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk.tendsto_atTop).div_const 2
  filter_upwards [ht.eventually (gt_mem_nhds hν),
    Metric.tendstoUniformlyOn_iff.mp hx (width n b) hν,
    average_eventually (d := d) (ε := ε) (C := C) (L := L) (V := V) (r := r)
      Hbox.gas hK hw hi hlim hν hν] with j hη hu ha
  let a := Classical.choice (hpass (k j))
  obtain ⟨l,hl,ht,ht',hcut,⟨A⟩⟩ := a.p.mark_two
  let cut : a.x.Cut l := ⟨hl,ht,ht',hcut⟩
  obtain ⟨hm,hs,hcost,hsmall⟩ := hmass (k j) a
  refine ⟨a,l,cut,A,a.local_from_average Hbox hm hs hcost hc hb hb' hη.le cut A
    hmark hoff hbound hF hF₀ ?_ ?_ hsmall⟩
  · intro t ht
    have h := hu t ht
    rw [dist_comm,Real.dist_eq] at h
    exact h.le
  intro i
  have h := hmark.2.2.2 i
  have hs := Ioo_subset_Icc_self h.1
  exact ha a (fun t => Y i t+3) (s i) (hs.2.trans (by norm_num))
    (marker_window hmark hF hF₀ hb hb' i) (field_deriv hs hν he h.2.2.1
      (marker_window hmark hF hF₀ hb hb' i))
end Glass.TrainMesh12


