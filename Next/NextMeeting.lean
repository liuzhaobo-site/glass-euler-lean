import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set
namespace Glass

/-- Position after elapsed time t on the current affine segment. -/
noncomputable def frontAt {ι : Type*} (x v : ι → ℝ) (t : ℝ) (i : ι) :=
  x i + t * v i

/-- The first meeting in a closed time horizon may consist of several
disjoint binary meetings. A tie at the initial instant is resolved by
the strict speed ordering within that group. -/
theorem next_meeting {ι : Type*} [Fintype ι] [LinearOrder ι]
    {x v : ι → ℝ} {T : ℝ} (hx : Monotone x)
    (hv : ∀ i j, i < j → x i = x j → v i < v j)
    (htr : ∀ t : ℝ, 0 < t → ∀ i j k, i < j → j < k →
      frontAt x v t i = frontAt x v t j → frontAt x v t j = frontAt x v t k → False)
    (hT : 0 < T) :
    (∀ t ∈ Ioc (0:ℝ) T, StrictMono (frontAt x v t)) ∨
      ∃ t ∈ Ioc (0:ℝ) T, (∀ s ∈ Ioo 0 t, StrictMono (frontAt x v s)) ∧
        Monotone (frontAt x v t) ∧
        (∃ i j, i < j ∧ frontAt x v t i = frontAt x v t j) ∧
        ∀ i j, i < j → frontAt x v t i = frontAt x v t j → i ⋖ j ∧ v j < v i := by
  let D : Set (ι × ι) := {z | z.1 < z.2 ∧ v z.2 < v z.1}
  let τ (z : ι × ι) := (x z.2 - x z.1) / (v z.1 - v z.2)
  have hτ (z : ι × ι) (hz : z ∈ D) : 0 < τ z := by
    have hl := (hx hz.1.le).lt_of_ne fun he => hz.2.not_ge (hv _ _ hz.1 he).le
    exact div_pos (sub_pos.mpr hl) (sub_pos.mpr hz.2)
  have hsep (s : ℝ) (hs : 0 < s) {i j : ι} (hij : i < j) (h : v i ≤ v j) :
      frontAt x v s i < frontAt x v s j := by
    rcases (hx hij.le).eq_or_lt with he|hl
    · exact add_lt_add_of_le_of_lt he.le (mul_lt_mul_of_pos_left (hv i j hij he) hs)
    · exact add_lt_add_of_lt_of_le hl (mul_le_mul_of_nonneg_left h hs.le)
  obtain ⟨t,ht,hmin⟩ := ((D.toFinite.image τ).isCompact.insert T).exists_isLeast
    (insert_nonempty _ _)
  have htT : t ≤ T := hmin (mem_insert _ _)
  have ht₀ : 0 < t := by
    rcases ht with rfl|⟨z,hz,rfl⟩
    · exact hT
    · exact hτ z hz
  have hbound {i j : ι} (hij : i < j) (h : v j < v i) :
      t * (v i-v j) ≤ x j-x i :=
    (le_div_iff₀ (sub_pos.mpr h)).mp (hmin (Or.inr ⟨(i,j),⟨hij,h⟩,rfl⟩))
  have hbefore (s : ℝ) (hs : s ∈ Ioo 0 t) : StrictMono (frontAt x v s) := by
    intro i j hij
    rcases le_or_gt (v i) (v j) with h|h
    · exact hsep s hs.1 hij h
    have hl := (mul_lt_mul_of_pos_right hs.2 (sub_pos.mpr h)).trans_le (hbound hij h)
    unfold frontAt
    linarith only [hl]
  have hmono : Monotone (frontAt x v t) := by
    refine monotone_iff_forall_lt.mpr fun i j hij => ?_
    rcases le_or_gt (v i) (v j) with h|h
    · exact (hsep t ht₀ hij h).le
    unfold frontAt
    linarith only [hbound hij h]
  by_cases hhit : ∃ i j, i < j ∧ frontAt x v t i = frontAt x v t j
  · refine Or.inr ⟨t,⟨ht₀,htT⟩,hbefore,hmono,hhit,?_⟩
    intro i j hij he
    refine ⟨⟨hij,?_⟩,lt_of_not_ge fun h => (hsep t ht₀ hij h).ne he⟩
    intro k hik hkj
    have hl := (hmono hik.le).antisymm ((hmono hkj.le).trans he.ge)
    exact htr t ht₀ i k j hik hkj hl (hl.symm.trans he)
  left
  have he : t = T := by
    rcases ht with he|⟨⟨i,j⟩,hij,he⟩
    · exact he
    exfalso
    apply hhit
    refine ⟨i,j,hij.1,?_⟩
    have h : t * (v i-v j) = x j-x i := (eq_div_iff (sub_pos.mpr hij.2).ne').mp he.symm
    unfold frontAt
    linarith only [h]
  intro s hs
  rcases (hs.2.trans_eq he.symm).eq_or_lt with rfl|hl
  · exact fun i j hij => (hmono hij.le).lt_of_ne fun h => hhit ⟨i,j,hij,h⟩
  · exact hbefore s ⟨hs.1,hl⟩

end Glass
