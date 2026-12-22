import Refine12
import Push12
namespace Glass.Interaction12.Fan
open Initial12 Evolution12 New12
variable {γ δ : ℝ} {K : Set Point} {p : Point} {A : WaveEvent.Result} {F : Fan}

theorem Realizes.place (h : Realizes γ δ K p A F) (j : ℕ) (hj : j < F.row.n) :
    (∃ i : Fin 3, ∃ k < (F.block i.castSucc).n, j = F.slot i.castSucc + k ∧
      family (F.row.f j) = i.castSucc) ∨
      (j = F.slot 3 ∧ F.row.f j = .auxiliary A.2) := by
  change j < F.l.n+F.c.n+F.r.n+F.a.n at hj
  by_cases hl : j < F.l.n
  · have he := (F.block_at 0 (j := j) hl).2
    left
    refine ⟨0,j,hl,(Nat.zero_add _).symm,?_⟩
    have eq : F.row.f j = F.l.f j := by simpa [slot,block] using he
    rw [eq]; exact h.left.fam j hl
  by_cases hc : j < F.l.n+F.c.n
  · let q := j-F.l.n
    have hq : q < F.c.n := by dsimp [q]; omega
    have he : j = F.slot 1 + q := by simp [slot,q]; omega
    left
    refine ⟨1,q,hq,he,?_⟩
    rw [he,(F.block_at 1 hq).2]
    exact h.center.fam q hq
  by_cases hr : j < F.l.n+F.c.n+F.r.n
  · let q := j-(F.l.n+F.c.n)
    have hq : q < F.r.n := by dsimp [q]; omega
    have he : j = F.slot 2 + q := by simp [slot,q]; omega
    left
    refine ⟨2,q,hq,he,?_⟩
    rw [he,(F.block_at 2 hq).2]
    exact h.right.fam q hq
  have hn := h.count
  have he : j = F.slot 3 := by simp [slot]; omega
  right
  exact ⟨he,by rw [he]; exact (F.block_at 3 (j := 0) (show 0 < F.a.n by omega)).2.trans (h.tail 0 (by omega))⟩

theorem Realizes.auxAt (h : Realizes γ δ K p A F) (ha : 0 < ‖A.2‖) :
    F.slot 3 < F.row.n ∧ F.row.f (F.slot 3) = .auxiliary A.2 := by
  have hn : 0 < F.a.n := by
    by_contra! he
    rw [← h.cost,Piece.mass,Nat.eq_zero_of_le_zero he,Finset.range_zero,Finset.sum_empty] at ha
    exact (lt_irrefl _ ha)
  obtain ⟨hm,hf⟩ := F.block_at 3 (j := 0) hn
  exact ⟨hm,hf.trans (h.tail 0 hn)⟩
end Glass.Interaction12.Fan

namespace Glass.Inherit12.Transfer
open Initial12 Evolution12 Interaction12 New12 Finset
variable {γ δ ε C t : ℝ} {K : Set Point} {b : SlabData} {u v : Fin b.m}
  {hi : Incident b t u v} {h : RowOK γ δ K b} {simple : Bool}
  {U : Update γ δ ε C K simple hi h} (T : Transfer U)

theorem one_le (j) : T.fresh j ≤ U.E.charge U.A :=
  (single_le_sum (f := T.fresh) (fun i _ => T.nonneg i) (mem_univ j)).trans T.cost

def HasInput (j : Fin (splice hi h U.F).w) : Prop :=
    (0 < T.l ∧ j.val = (splice hi h U.F).left) ∨
    (0 < T.r ∧ j.val = (splice hi h U.F).right)

theorem dichotomy (j) : T.HasInput j ∨ T.fresh j = size (U.d.localFront j) := by
  have hl := T.hl.1
  have hr := T.hr.1
  have e := T.exactSize j
  unfold HasInput
  by_cases hh : 0 < T.l ∧ j.val = (splice hi h U.F).left
  · exact Or.inl (.inl hh)
  by_cases hj : 0 < T.r ∧ j.val = (splice hi h U.F).right
  · exact Or.inl (.inr hj)
  right
  have z {x : ℝ} (hx : 0 ≤ x) (P : Prop) [Decidable P] (y : ℝ) (hn : ¬ (0 < x ∧ P)) :
      (if P then x*y else 0) = 0 := by
    split
    next ht =>
      have hz : x = 0 := le_antisymm (le_of_not_gt (fun h => hn ⟨h,ht⟩)) hx
      rw [hz,zero_mul]
    · rfl
  rw [z hl _ _ hh,z hr _ _ hj,zero_add,zero_add] at e
  exact e.symm

theorem forced (j) (hg : U.E.charge U.A < size (U.d.localFront j)) :
    T.HasInput j :=
  (T.dichotomy j).resolve_right (fun e => hg.not_ge (e.symm.trans_le (T.one_le j)))

theorem at_aux (j) (ha : family (U.d.localFront j) = 3)
    (hl : family (b.f u) ≠ 3) (hr : family (b.f v) ≠ 3) :
    T.fresh j = size (U.d.localFront j) := by
  apply (T.dichotomy j).resolve_left
  rintro (⟨hp,he⟩|⟨hp,he⟩)
  · obtain ⟨_,l,hj,hf,_⟩ := T.left hp
    rw [Fin.ext (he.trans hj.symm),hf] at ha
    exact hl ha
  · obtain ⟨_,l,hj,hf,_⟩ := T.right hp
    rw [Fin.ext (he.trans hj.symm),hf] at ha
    exact hr ha

theorem ordinary_simple {i l : Fin 3} {x y : ℝ} (he : U.E = .ordinary i l x y true)
    (j) (hp : 0 < T.fresh j) : family (U.d.localFront j) = 3 := by
  have hs := U.solve.2.1
  have hd := U.data
  rw [he] at hs hd
  obtain ⟨_,p,q,hp₁,hp₂⟩ := hd
  have hc := T.cost
  change U.A.1 = waveSlot i x + waveSlot l y at hs
  rw [he,WaveEvent.charge,hs,strengthMass_predicted,zero_add] at hc
  have hm : 0 < ‖U.A.2‖ := hp.trans_le ((single_le_sum (f := T.fresh)
    (fun i _ => T.nonneg i) (mem_univ j)).trans hc)
  obtain ⟨ha,hf⟩ := U.fan.auxAt hm
  let a : Fin (splice hi h U.F).w := ⟨_,ha⟩
  have hu : U.d.localFront a = .auxiliary U.A.2 := (U.steps a).trans hf
  have heq : family (U.d.localFront a) = 3 := by rw [hu]; rfl
  have hpay := T.at_aux a heq (by rw [hp₁]; change i.castSucc ≠ 3; fin_cases i <;> decide)
    (by rw [hp₂]; change l.castSucc ≠ 3; fin_cases l <;> decide)
  rw [hu] at hpay
  simp [size,SliceFront.physicalMass,SliceFront.extra] at hpay
  by_cases hja : j = a
  · rwa [hja]
  have hk := single_le_sum (f := T.fresh) (fun i _ => T.nonneg i)
    (mem_erase.mpr ⟨hja,mem_univ _⟩ : j ∈ univ.erase a)
  rw [← add_sum_erase _ _ (mem_univ a),hpay] at hc
  linarith

theorem crossing_all {e : Point} {i : Fin 3} {x : ℝ} (he : U.E = .crossing e i x)
    (hδ : 0 < δ) (hx : C*‖e‖ < 1) (hy : C*|x| < 1/2)
    (j : Fin (splice hi h U.F).w) : T.HasInput j := by
  have hs := U.solve.2.1
  have hd := U.data
  have hc := U.solve.2.2.2
  rw [he] at hs hd hc
  change U.A.1 = waveSlot i x at hs
  change ‖U.A.2-e‖ ≤ C*‖e‖*|x| at hc
  obtain ⟨hl,q,hr⟩ := hd
  have ha := (h u).2.2.2
  have hb := (h v).2.2.2
  rw [hl] at ha
  rw [hr] at hb
  simp [size,SliceFront.physicalMass,SliceFront.extra] at ha hb
  have h₁ : ‖U.A.2-e‖ < |x| := hc.trans_lt (by nlinarith [abs_pos.mpr hb])
  have h₂ : ‖U.A.2-e‖ < ‖U.A.2‖ := by
    have h3 := norm_le_norm_sub_add e U.A.2
    rw [norm_sub_rev] at h3
    nlinarith [norm_pos_iff.mpr ha]
  apply T.forced
  rw [he,WaveEvent.charge,U.steps]
  rcases U.fan.place j.val j.isLt with ⟨l,k,hk,hj,_⟩|⟨_,hj⟩
  · have hm : (U.F.block l.castSucc).mass = |waveComponent l U.A.1| := by
      fin_cases l
      · exact U.fan.left.mass
      · exact U.fan.center.mass
      · exact U.fan.right.mass
    have hp : 0 < (U.F.block l.castSucc).mass := by
      unfold Piece.mass
      exact sum_pos (fun n hn => (by
        have hl' := (U.F.block_at l.castSucc (mem_range.mp hn))
        rw [← hl'.2]
        exact (U.fan.valid.2.2.1 _ hl'.1).2.2.2)) ⟨k,mem_range.mpr hk⟩
    rw [hm,hs,waveComponent_slot] at hp
    have hli : l = i := by by_contra hh; simp [hh] at hp
    subst l
    have hi₁ : x ≤ δ ∨ i = 1 := by
      by_cases hq : x ≤ 0 ∨ i = 1
      · exact hq.imp_left fun h => h.trans hδ.le
      have hn := (h v).1
      rw [hr] at hn
      have ht := hn.2.2.2.2.2
      rw [ite_eq_right hq] at ht
      exact Or.inl ht.1
    have hw : waveComponent i U.A.1 = x := by simp [hs,waveComponent_slot]
    have hd' := U.fan.unsplit i (by rw [hw]; exact hi₁)
    obtain ⟨_,r,hf⟩ := U.fan.single_at i (by rw [hw]; exact hb) (by rw [hw]; exact hi₁)
    rw [show k = 0 by omega,add_zero] at hj
    rw [hj,hf,hw]
    simpa [size,SliceFront.physicalMass,SliceFront.extra]
  · rw [hj]; simpa [size,SliceFront.physicalMass,SliceFront.extra]
end Glass.Inherit12.Transfer

namespace Glass.Inherit12.Transfer
open Initial12 Evolution12 Interaction12 New12 Finset
variable {γ δ ε C t : ℝ} {K : Set Point} {b : SlabData} {u v : Fin b.m}
  {hi : Incident b t u v} {h : RowOK γ δ K b} {simple : Bool}
  {U : Update γ δ ε C K simple hi h} (T : Transfer U)

theorem exact_phys {i l : Fin 3} {x y : ℝ} (he : U.E = .ordinary i l x y false)
    (j : Fin (splice hi h U.F).w) : family (U.d.localFront j) ≠ 3 := by
  have hs := U.solve.2.1
  rw [he] at hs
  change U.A.2 = 0 at hs
  rw [U.steps]
  rcases U.fan.place j.val j.isLt with ⟨i',k,hk,_,hf⟩|⟨_,hj⟩
  · rw [hf]; fin_cases i' <;> decide
  · have ht := (U.fan.valid.2.2.1 j.val j.isLt).2.2.2
    rw [hj,hs] at ht
    simp [size,SliceFront.physicalMass,SliceFront.extra] at ht

theorem modes (hδ : 0 < δ) (hl : C * size (b.f u) < 1) (hr : C * size (b.f v) < 1/2)
    (j) (hp : 0 < T.fresh j) :
    ((family (b.f u) = 3 ∨ family (b.f v) = 3) → T.HasInput j) ∧
    (family (b.f u) ≠ 3 → family (b.f v) ≠ 3 →
      (simple = false → family (U.d.localFront j) ≠ 3) ∧
      (simple = true → family (U.d.localFront j) = 3)) := by
  have hd := U.data
  cases he : U.E with
  | ordinary i l x y mode =>
    rw [he] at hd
    obtain ⟨hm,p,q,h₁,h₂⟩ := hd
    have hn : family (b.f u) ≠ 3 := by rw [h₁]; change i.castSucc ≠ 3; fin_cases i <;> decide
    have hn' : family (b.f v) ≠ 3 := by rw [h₂]; change l.castSucc ≠ 3; fin_cases l <;> decide
    refine ⟨fun ha => False.elim (ha.elim hn hn'),fun _ _ => ⟨fun a => ?_,fun a => ?_⟩⟩
    · rw [hm.trans a] at he
      exact exact_phys he j
    · rw [hm.trans a] at he
      exact T.ordinary_simple he j hp
  | crossing e i x =>
    rw [he] at hd
    obtain ⟨h₁,q,h₂⟩ := hd
    rw [h₁] at hl
    rw [h₂] at hr
    exact ⟨fun _ => T.crossing_all he hδ
      (by simpa [size,SliceFront.physicalMass,SliceFront.extra] using hl)
      (by simpa [size,SliceFront.physicalMass,SliceFront.extra] using hr) j,
      fun hn => False.elim (hn (by rw [h₁]; rfl))⟩

end Glass.Inherit12.Transfer

