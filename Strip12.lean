import RightState12

open Finset
noncomputable section
namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12 StartRow12
def other (cut : Bool) (b : SlabData) (j : ℕ) :=
  ∑ i : Fin b.m with (cut = true → i.val ≠ j) ∧ (family (b.f i) ≠ 2 ∨ 1/2 < slabPos b 0 i), size (b.f i)

namespace Base
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

theorem strip (cut : Bool) (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (n : ℕ) (hn : n ≤ x.n) (j : Fin (x.b 0).m)
    (hj : family ((x.b 0).f j) = 2) (hp : 0 < h.labels.weight (h.key j) n)
    (ha : 2 ≤ slabPos (x.b 0) 0 j) (t : ℝ) (ht : t ∈ Set.Icc (x.t n) 2) :
    (∑ l : Fin (x.b n).m with (cut = true → l.val ≠ h.labels.loc n (h.key j)) ∧
       h.path (h.key j) n t - 3/8 ≤ slabPos (x.b n) t l, size ((x.b n).f l)) ≤
     other cut (x.b 0) j.val + 8*C*acoustic (x.b 0)*mass (x.b 0) := by
  let P (l : ℕ) := (cut = true → l ≠ h.labels.loc n (h.key j)) ∧
    h.path (h.key j) n t - 3/8 ≤ pos (x.b n) t l
  let Q (l : ℕ) := (cut = true → l ≠ j.val) ∧ (fam (x.b 0) l ≠ 2 ∨ 1/2 < pos (x.b 0) 0 l)
  classical
  have hf : h.labels.kind (h.key j) = 2 := by
    unfold Transfers.kind
    rw [(h.key_data j).1,(h.key_data j).2]
    change fam (x.b 0) j.val = 2
    simp [fam,hj]
  have hmain := (h.cone _ (h.key_data j).1 hf n hn hp ht.1).1
  rw [(h.launch j).2.2] at hmain
  have lift : ∀ i, h.labels.birth i = 0 → 0 < h.labels.weight i n → P (h.labels.loc n i) →
      Q (h.labels.start i) := by
    intro i hi hu hl
    obtain ⟨w,rfl⟩ := h.from_zero i hi
    rw [(h.key_data w).2]
    refine ⟨fun hc he => hl.1 hc (by rw [show w = j from Fin.ext he]),?_⟩
    by_contra! he
    have hw : h.labels.kind (h.key w) = 2 := by
      unfold Transfers.kind
      rw [hi,(h.key_data w).2]
      exact he.1
    have hback := (h.cone _ hi hw n hn hu ht.1).2
    have hx : h.path (h.key w) 0 0 ≤ 1/2 := by
      rw [(h.launch w).2.2]
      simpa [pos] using he.2
    have hh : h.path (h.key j) n t - 3/8 ≤ h.path (h.key w) n t := hl.2
    linarith only [hx,hh,hback,hmain,ht.2,ha]
  simpa [P,Q,pos,fam,other] using h.outside sel hc hs n hn P Q lift
end Base
end Glass.Walk12.Chain

namespace Glass.Walk12.Chain
open New12 Initial12 Interaction12 Evolution12 StartRow12

theorem other_total {b : SlabData} (j : Fin b.m) (ha : 2 ≤ slabPos b 0 j) :
    other false b j.val = size (b.f j) + other true b j.val := by
  unfold other
  rw [sum_filter,sum_filter,← add_sum_erase _ _ (mem_univ j)]
  have hj : 1/2 < slabPos b 0 j := by linarith
  simp only [Bool.false_eq_true,false_implies,true_implies,true_and,hj,or_true,ite_true]
  congr 1
  rw [← add_sum_erase _ (fun i => if (i.val ≠ j.val ∧
      (family (b.f i) ≠ 2 ∨ 1/2 < slabPos b 0 i)) then size (b.f i) else 0) (mem_univ j)]
  simp only [ne_eq,not_true_eq_false,false_and,ite_false,zero_add]
  exact sum_congr rfl fun i hi => by simp [show i.val ≠ j.val from fun he =>
    (mem_erase.mp hi).1 (Fin.ext he)]

namespace Base
variable {γ δ ε C X : ℝ} {K : Set Point} {B m : ℕ} {x : Chain}
    (h : x.Base γ δ ε C X K B)

theorem upper (sel : h.Selected m) (hc : 0 ≤ C) (hs : 8*C*mass (x.b 0) ≤ 1)
    (n : ℕ) (hn : n ≤ x.n) (ht : x.t n ≤ 2) (j : Fin (x.b 0).m)
    (hj : family ((x.b 0).f j) = 2) (hp : 0 < h.labels.weight (h.key j) n)
    (ha : 2 ≤ slabPos (x.b 0) 0 j) (l : Fin (x.b n).m) (hl : h.labels.loc n (h.key j) = l.val) :
    size ((x.b n).f l) ≤ size ((x.b 0).f j) + other true (x.b 0) j.val +
      8*C*acoustic (x.b 0)*mass (x.b 0) := by
  have hq := h.strip false sel hc hs n hn j hj hp ha (x.t n) ⟨le_rfl,ht⟩
  rw [other_total j ha] at hq
  refine le_trans ?_ hq
  apply single_le_sum (f := fun u => size ((x.b n).f u)) (a := l)
  · exact fun u _ => ((h.rows n hn).legal u).2.2.2.le
  apply mem_filter.mpr
  have he : h.path (h.key j) n (x.t n) = slabPos (x.b n) (x.t n) l := by
    simp [path,hl,FrontHistory.position,G]
  exact ⟨mem_univ _,by simp,by rw [he]; linarith⟩
end Base
end Glass.Walk12.Chain

