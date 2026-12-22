import Paper.Sections.DyadicTable

/-! §9, (9.1). Sum once over distinct principal waves and embed the
dyadic table into an arbitrary label type containing the ordinary d family. -/
noncomputable section
open Set Finset
namespace Glass.DyadicLabel
variable {N n L : ℕ} {b H : ℝ} {κ ν : Type}

theorem sum_mass (N n : ℕ) (hb : 0 ≤ b) :
    (∑ a : DyadicLabel N n, mass b a) ≤ 8*b := by
  rw [← sum_fiberwise univ level (mass b)]
  have hsum (j : Fin (n+1)) :
      (∑ a : DyadicLabel N n with level a = j, mass b a) ≤ 4*b*(1/2:ℝ)^j.val := by
    calc
      _ = ∑ _i ∈ univ.filter (fun a : DyadicLabel N n => level a = j), b / 4^j.val := by
        exact sum_congr rfl fun i hi => by rw [mass,(mem_filter.mp hi).2]
      _ ≤ 4*(2:ℝ)^j.val * (b / 4^j.val) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast count N j) (by positivity)
      _ = _ := by
        rw [show (1/2:ℝ) = 2/4 by norm_num,div_pow]
        ring
  refine (sum_le_sum fun j _ => hsum j).trans ?_
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j)]
  have hg : (∑ j ∈ Finset.range (n+1), (1/2:ℝ)^j) ≤ 2 := by
    linarith only [geom_sum_mul_neg (1/2:ℝ) (n+1),show 0 ≤ (1/2:ℝ)^(n+1) by positivity]
  exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4*b)).trans_eq (by ring)

variable (e : DyadicLabel N n ↪ κ)

def indices (j : Fin (n+1)) (u : Fin (10*N)) := e (ofCell j u)

def principals : Finset κ := univ.map e

theorem unique : DyadicUnique (indices e) := by
  intro j u v h
  exact congrArg e ((ofCell_iff j j u v).mpr ⟨rfl,h⟩)

theorem member (j : Fin (n+1)) (u : Fin (10*N)) :
    indices e j u ∈ principals e :=
  mem_map.mpr ⟨ofCell j u,mem_univ _,rfl⟩

theorem covered : ∀ a ∈ principals e, ∃ j u, indices e j u = a := by
  intro a ha
  obtain ⟨d,_,rfl⟩ := mem_map.mp ha
  obtain ⟨j,u,rfl⟩ := cover d
  exact ⟨j,u,rfl⟩

theorem table {F : MeshRun (Fin L) κ ν N n H} (hN : 2^n ≤ N)
    (hs : ∀ a, F.d.X (e a) 0 = start H a) :
    PrincipalTable F (indices e) (principals e) :=
  ⟨member e,fun j u => hs (ofCell j u),fine hN⟩

theorem assigned_mass {F : MeshRun (Fin L) κ ν N n H}
    (hm : ∀ a, F.d.m (e a) 0 = mass b a) (j : Fin (n+1)) (u : Fin (10*N)) :
    F.d.m (indices e j u) 0 = b / 4^j.val :=
  hm (ofCell j u)

theorem initial_total [Fintype κ] {d : TrialBand κ .d H} (hb : 0 ≤ b)
    (hm : ∀ a, d.m (e a) 0 = mass b a) (hz : ∀ i ∉ principals e, d.m i 0 = 0) :
    d.total 0 ≤ 8*b := by
  have hs : (∑ i ∈ principals e, d.m i 0) = ∑ i, d.m i 0 :=
    sum_subset (subset_univ _) fun i _ hi => hz i hi
  have he : d.total 0 = ∑ i, d.m i 0 := by simp [TrialBand.total,runningMass]
  rw [he,← hs,principals,sum_map]
  simp_rw [hm]
  exact sum_mass N n hb

end Glass.DyadicLabel
