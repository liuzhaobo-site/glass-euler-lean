import Append12
import Edge12

namespace Glass.Walk12.Chain
open New12 New12.Births Initial12 Interaction12 Evolution12 Refine12 Respeed12 Thin12
noncomputable section
variable {γ δ ε C D X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}

theorem Base.control (h : x.Base γ δ ε C X K B) (sel : h.Selected m)
    (hc : 0 ≤ C) (hd : 0 < δ)
    (small : 8*C*(h.book.track h.routing).cohort.initial ≤ 1) :
    mass (x.b x.n) ≤ 2*(h.book.track h.routing).cohort.initial := by
  have sm := small
  rw [h.book.initial h.routing] at sm
  let r := h.record.rows.run (budget (G := x.G) h.book h.routing h.record.rows hc sm (h.cost sel))
    (h.policy sel hd).cut
  refine (r.mass_bounds x.n le_rfl).1.trans ?_
  change 2*(h.book.track h.routing).cohort.trace.order.stock (h.book.track h.routing).cohort.w 0 ≤ _
  rw [(h.book.track h.routing).cohort.stock]

theorem prolong (H : Box γ D ε K) (hK : IsCompact K) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
    ∀ {x : Chain} {δ X : ℝ} {B m : ℕ}
      (h : x.Base γ δ ε C X K B), h.Selected m →
      0 < δ → 2*cap ε (δ/4)+2 ≤ B →
      8*C*(h.book.track h.routing).cohort.initial ≤ 1 →
      2*(h.book.track h.routing).cohort.initial ≤ ρ →
      x.t (x.n+1) < 8 →
      ∃ (y : Add x) (v : y.Valid γ δ ε C K B), (v.base h).Selected m := by
  obtain ⟨r,C,hr,hC,go⟩ := Thin12.continuation H hK
  have hD := H.lip.1
  have hε := H.small
  refine ⟨min r (D*ε/(2*(D+1))),C,by positivity,hC,?_⟩
  intro x δ X B m h sel hd hB hs hρ ht
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hρ
  have hg := h.rows x.n le_rfl
  obtain ⟨i,j,hi⟩ := hg.meet ht
  let flag := decide (m ≤ Add.nextOrder h i.val)
  obtain ⟨e⟩ := go h.record (h.policy sel hd) hd hs hr₁
    (h.cost sel) h.fine h.follow hi flag
  have hm := h.control sel hC.le hd hs
  have hcm : C*mass (x.b x.n) ≤ 1/4 := by
    linarith only [mul_le_mul_of_nonneg_left hm hC.le,hs]
  have hdm : (D+1)*(2*mass (x.b x.n)) ≤ D*ε := by
    have hd' := (le_div_iff₀ (by positivity : 0 < 2*(D+1))).mp (hm.trans hr₂)
    linarith only [hd']
  obtain ⟨c,t,hct⟩ := e.successor H hd hg.tails.1 hg.tails.2
    (hcm.trans (by norm_num)) hdm ht hg.binary
  have localSize (l : Fin (x.b x.n).m) :
      C*size ((x.b x.n).f l) ≤ 1/4 := by
    apply le_trans _ hcm
    apply mul_le_mul_of_nonneg_left _ hC.le
    unfold mass
    exact Finset.single_le_sum (fun k _ => (hg.legal k).2.2.2.le) (Finset.mem_univ _)
  let y : Add x := ⟨t,c,splice hi hg.legal e.U.F,
    fun q => if q < (x.b x.n).m then e.parts.rate q else 0,
    i.val,e.parts.born,flag⟩
  have hv : y.Valid γ δ ε C K B :=
    ⟨hct.row,e.born_nn,e.born_support hd hε hB,
      hct.edge ((localSize i).trans_lt (by norm_num)) ((localSize j).trans_lt (by norm_num))⟩
  exact ⟨y,hv,hv.selected h sel decide_eq_true_iff⟩

end
end Glass.Walk12.Chain

