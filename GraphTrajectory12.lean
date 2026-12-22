import GraphNorm12
import GraphParam12
import SeedDomain12

/-! Derive (4.7) for refining actual histories solely from initial sampling
accuracy, label budgets and transversality. Spacetime convergence and the
vanishing of nonphysical errors follow from the construction. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Glass.Evolution12.Run.Graph
open New12 Cauchy12 MixedGrid12 Initial12
variable {γ L V J A κ T : ℝ} {K : Set (ℝ × ℝ × ℝ)} {Γ : ℝ → ℝ} {f : Profile}

/-- A full history specified by its initial row and its actual wave labels. -/
def Sampled (γ L J A V : ℝ) (K : Set (ℝ × ℝ × ℝ)) (Γ : ℝ → ℝ) (κ : ℝ)
    (n : ℕ) (f : Profile) (e : ℝ) : Prop :=
  ∃ (G : FrontHistory) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (C M : ℝ) (r : Run G ι γ L (mesh n) C 2 K n),
    G.t (G.N+1) = 8 ∧ r.Initial J A V M ∧ l1 L (slabProfile γ (G.b 0) 0) f ≤ e ∧ Slope G Γ κ

theorem Sampled.path {n : ℕ} {e : ℝ} (s : Sampled γ L J A V K Γ κ n f e)
    (hg : 1 < γ) (hJ : WaveConstant γ J K) :
    ∃ U : Path, Actual γ L V (mesh n) ((1/2:ℝ)^(n+1)*V) K U ∧
      Prepared γ L V J A V ((1/2:ℝ)^(n+1)*V) K Γ κ U ∧ l1 L (U 0) f ≤ e := by
  obtain ⟨G,ι,fi,de,C,M,r,hend,hr,he,hs⟩ := s
  have ht : r.total ≤ V := le_trans (le_mul_of_one_le_left r.total_nonneg
    (show (1:ℝ) ≤ J+1+C by linarith only [hJ.1,r.coeff])) hr.2.2
  have hB : r.aux ≤ (1/2:ℝ)^(n+1)*V := mul_le_mul_of_nonneg_left ht (by positivity)
  obtain ⟨U,h₀,hu⟩ := r.evolves hend hg (Row.portion n).1.le le_rfl hB
  exact ⟨U,⟨G,ι,fi,de,C,r.total,n,r,le_rfl,ht,hu⟩,
    ⟨G,ι,fi,de,mesh n,C,r.total,n,r,ht,hu,hs,le_rfl,hr.2⟩,by rw [h₀]; exact he⟩

theorem fragment_cauchy {w : Data} (a : Fragment γ L V K 8 w) (h : Later γ V K T) :
    Tendsto (fun n : ℕ × ℕ => ∫ t in Ioo (0:ℝ) 8, l1 L (a.U n.1 t) (a.U n.2 t))
      atTop (𝓝 0) := by
  let A := fun n : ℕ × ℕ => ∫ t in Ioo (0:ℝ) 8, l1 L (a.U n.1 t) (a.U n.2 t)
  have pos (n) : 0 ≤ A n := integral_nonneg fun t => l1_nonneg L (a.U n.1 t) (a.U n.2 t)
  refine squeeze_zero pos (fun n : ℕ × ℕ => strip_dist a a h n.1 n.2 L) ?_
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have ht := (((((a.at_zero.comp h₁).dist (a.at_zero.comp h₂)).add
    (a.err.comp h₁)).add (a.err.comp h₂)).const_mul T).const_mul 8
  simpa only [Function.comp_def,dist_self,add_zero,mul_zero] using ht

theorem trajectory_47 (hg : 1 < γ) (hK : IsCompact K) :
    ∃ R D : ℝ, 0 < R ∧ 0 < D ∧ ∀ {L κ A V J : ℝ} {Γ : ℝ → ℝ} {f : Profile} {e : ℕ → ℝ},
      0 < L → L ≤ 4 → 0 < V → V ≤ R → 0 < κ → 0 ≤ A → A ≤ 1/2 →
      WaveConstant γ J K → Continuous Γ → (∀ x, Γ x ∈ Icc 0 8) →
      Integrable f (dx L) → Tendsto e atTop (𝓝 0) →
      (∀ n, Sampled γ L J A V K Γ κ n f (e n)) →
      ∃ g : Profile, IsTrace γ L V L κ K Γ (seed γ L f) g ∧
        (∀ g', IsTrace γ L V L κ K Γ (seed γ L f) g' → SliceEq L g g') ∧
        let u := fun x => p2 γ (g x) - p2 γ (reference γ)
        let d := fun x => entropy γ (g x) - entropy γ (f x)
        eLpNorm d ∞ (dx L) + scalarTV L d ≤ ENNReal.ofReal (16*shockCoeff γ*A^3) ∧
        eLpNorm u ∞ (dx L) + tv2 L u ≤ ENNReal.ofReal (D*A) ∧
        ((∀ x, 6 ≤ Γ x) → eLpNorm u ∞ (dx L) + tv2 L u ≤ ENNReal.ofReal (D*A*V)) := by
  obtain ⟨R,D,hR,hD,est⟩ := estimate_47 hg hK
  obtain ⟨r,hr,later⟩ := small_later hg hK
  refine ⟨min (min R r) 1,D,by positivity,hD,?_⟩
  intro L κ A V J Γ f e hL hX hV hv hk hA hA' hJ hm hi hf he hs
  obtain ⟨⟨hv₁,hv₂⟩,hv₃⟩ := (and_congr_left' le_min_iff).mp (le_min_iff.mp hv)
  obtain ⟨T,_,h⟩ := later V hV hv₂
  choose U hu hp hi' using fun n => (hs n).path hg hJ
  have ht := squeeze_zero (fun n => l1_nonneg L (U n 0) f) hi' he
  have hd : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B := fun n : ℕ => (1/2:ℝ)^(n+1)*V
  have hb : Tendsto B atTop (𝓝 0) := by
    have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    simpa only [B,pow_succ,zero_mul] using (h₀.mul_const (1/2:ℝ)).mul_const V
  have h₀ : Tendsto (fun n => data γ (U n 0)) atTop (𝓝 (seed γ L f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact ht.congr (fun n => (seed_dist hg hK (hu n) hf).symm)
  let a : Fragment γ L V K 8 (seed γ L f) :=
    ⟨U,fun _ => 0,mesh,B,hu,fun _ => le_rfl,fun _ => by norm_num,
      by simpa only [zero_add] using hd.add hb,h₀⟩
  obtain ⟨g,hg',ht',he'⟩ := est hL hX hV.le hv₁ hk hA hA' hV.le hv₃ hJ hm hi hp hf ht
    (fun n => by positivity) hb (fragment_cauchy a h)
  have ht'' : IsTrace γ L V L κ K Γ (seed γ L f) g :=
    ⟨hg',a,fun n => ((hp n).shot hJ).tracked,ht'⟩
  exact ⟨g,ht'',fun _ h' => trace_unique hg hK hk hV.le hm.measurable (fun x _ => hi x)
    h ht'' h',he'⟩

end Glass.Evolution12.Run.Graph

