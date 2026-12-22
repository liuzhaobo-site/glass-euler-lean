import Paper.Sections.WaveExclusion

/-! §9.3. A positive-weight class has a closed envelope with attained
edges, including a class whose first and last centres coincide. -/
noncomputable section
open Set Real
namespace Glass
variable {H t w : ℝ} {L : ℕ} {H₀ : ℝ → ℝ} {a : TrialBand (Fin L) .a H} {l : Fin L}

def waveLeft (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) :=
  sInf (range fun i : waveGroup a H₀ w t l => a.X i t - w^5)

def waveRight (a : TrialBand (Fin L) .a H) (H₀ : ℝ → ℝ) (w t : ℝ) (l : Fin L) :=
  sSup (range fun i : waveGroup a H₀ w t l => a.X i t + w^5)

theorem wave_edges (hc : IsCutProfile H₀) (hw : 0 < w) (a : TrialBand (Fin L) .a H)
    (t : ℝ) (l : Fin L) :
    ∃ i j : waveGroup a H₀ w t l,
      waveLeft a H₀ w t l = a.X i t - w^5 ∧ waveRight a H₀ w t l = a.X j t + w^5 ∧
      ∀ k : waveGroup a H₀ w t l, a.X i t ≤ a.X k t ∧ a.X k t ≤ a.X j t := by
  let I := waveGroup a H₀ w t l
  let : Nonempty I := ⟨⟨l,(group_equivalence hc hw _ t).refl l⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun i : I => a.X i t) Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun i : I => a.X i t) Finset.univ_nonempty
  have hb (k : I) := And.intro (hi k (Finset.mem_univ _)) (hj k (Finset.mem_univ _))
  refine ⟨i,j,?_,?_,hb⟩
  · apply IsLeast.csInf_eq
    refine ⟨⟨i,rfl⟩,?_⟩
    rintro _ ⟨k,rfl⟩
    exact sub_le_sub (hb k).1 le_rfl
  · apply IsGreatest.csSup_eq
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro _ ⟨k,rfl⟩
    exact add_le_add_left (hb k).2 _

theorem wave_width (hc : IsCutProfile H₀) (hw : w ∈ Ioc (0:ℝ) (1/16))
    (ht : t ∈ Icc 0 H) (hs : SharedSpeed a H₀ w) (l : Fin L) :
    waveRight a H₀ w t l - waveLeft a H₀ w t l ∈ Icc (0:ℝ) w := by
  obtain ⟨i,j,hi,hj,h⟩ := wave_edges hc hw.1 a t l
  rw [hi,hj]
  have heq := group_equivalence hc hw.1 (fun k => a.X k 0) t
  have hp := heq.trans (heq.symm i.property) j.property
  have hd := le_trans (le_abs_self _) (a.group_distance hc hw.1 ht hs.1 hs.2.1 hp (hs.2.2 i j))
  have hz := hw.1
  have he := pow_le_pow_left₀ hz.le hw.2 4
  constructor
  · linarith only [(h i).2,pow_pos hz 5]
  · nlinarith only [hd,hz,mul_le_mul_of_nonneg_right he hz.le]

end Glass
