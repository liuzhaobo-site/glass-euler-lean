import FifthTrace12

/-! All signed pairs and all five transfers with an identified Green trace.
The version with prescribed train positions does not require continuity of
the solution operator or of the trace with respect to parameters. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ENNReal
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12
variable {γ : ℝ}

theorem traced_combine (hg : 1 < γ) :
    ∃ J G K Z s η E : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < Z ∧ 0 < s ∧ s ≤ 1 ∧
    0 < η ∧ 0 < E ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} (L R : Fin j → TrainData n c b),
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f →
      ∃ F M U W, ∃ (P : ℕ → Profile) (Y : ℕ → Path),
        F 0 = f ∧ Relay12.Run γ K Z (c*b/G^5) L R F M U W ∧ P 0 = F j ∧
        Restarted γ J c b P Y ∧ Retained γ b (Y 4) (P 5) ∧
        let u := midSamples n (incoming γ (P 5))
        let d := midSamples n (sal γ (P 5))
        (∀ i, |(u i).1| ≤ 1/4 ∧ |log (acousticC γ (u i).1 (d i))| ≤ b/8) ∧
        ∀ {a : Strengths n} {C D : ℝ}, E ≤ D →
          (∀ i, (L i).w = left a) → (∀ i, (R i).w = right a) →
          Recorded γ C L R F M U W → Forward γ C D c b j a u d := by
  obtain ⟨J,G,α,hJ,hG,hα,hfive⟩ := traced_five hg
  obtain ⟨s,K,Z,hs,hs',hK,hZ,hgo⟩ := trains hg hG
  obtain ⟨ζ,E,hζ,hE,hprep⟩ := Trains.prepare hg hJ
  obtain ⟨ξ,Q,hξ,hQ,hgrid⟩ := speed_test hg
  let η := min 1 (min α (min ζ (min ξ (1/(16*Q)))))
  refine ⟨J,G,K,Z,s,η,max E (max K Z),hJ,hG,hK,hZ,hs,hs',by unfold η; positivity,
    hE.trans_le (le_max_left _ _),?_⟩
  intro n j b c f L R hn hj hc hc' hb hb' hj' hf
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ : c ≤ 1 ∧ c ≤ α ∧ c ≤ ζ ∧ c ≤ ξ ∧ c ≤ 1/(16*Q) := by
    simpa only [η,le_min_iff] using hc'
  have hb₀ := hb'.trans ((mul_le_of_le_one_left hc.le hs').trans h₀)
  have hbc := mul_le_of_le_one_right hc.le hb₀
  have hG' := zero_lt_one.trans_le hG
  obtain ⟨F,M,U,W,hi,h⟩ := hgo L R hj hc h₀ hb hb' hj' hf
  have hcut : G^5*(c*b/G^5) ≤ c*b := by rw [mul_div_cancel₀ _ (by positivity : G^5 ≠ 0)]
  obtain ⟨P,Y,hp,hu,_,htr⟩ := hfive hb hb₀ (by positivity) hcut h₁ (h.full j le_rfl).norm
  refine ⟨F,M,U,W,P,Y,hi,h,hp,hu,htr,?_,?_⟩
  · intro i
    obtain ⟨hq,hχ⟩ := hgrid hn (mul_pos hc hb) (hbc.trans h₃) hu.final i
    have hq' := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 16*Q)).mp h₄) hb.le
    exact ⟨hq.trans (by linarith only [hq',hb₀]),hχ.trans (by linarith only [hq'])⟩
  intro a C D hd hl hr hrec
  obtain ⟨he,hk,hz⟩ : E ≤ D ∧ K ≤ D ∧ Z ≤ D := by simpa only [max_le_iff] using hd
  exact hprep he (hbc.trans h₂) (h.recorded hl hr hrec) (h.first hk hc hb)
    (by rw [hp]) (by rw [hp]; exact (h.last hz hj).2) hu.toChain



theorem traced_stitch (hg : 1 < γ) :
    ∃ J G K Z s η E H : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < Z ∧ 0 < s ∧ s ≤ 1 ∧
    0 < η ∧ 0 < E ∧ 0 < H ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} {a : Strengths n}
      {x y : Fin j → Fin n → ℝ},
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f →
      ‖a‖ ≤ √c*b → (∀ i, Monotone (x i)) → (∀ i, Monotone (y i)) →
      (∀ i k, x i k ∈ Icc (0:ℝ) (1/2)) → (∀ i k, y i k ∈ Icc (0:ℝ) (1/2)) →
      ∃ L R : Fin j → TrainData n c b,
        (∀ i, (L i).w = Trains.left a ∧ (L i).z = x i ∧
          (R i).w = Trains.right a ∧ (R i).z = y i) ∧
        ∃ F M X W, ∃ (P : ℕ → Profile) (Y : ℕ → Path) (U : Path),
        F 0 = f ∧ Relay12.Run γ K Z (c*b/G^5) L R F M X W ∧ P 0 = F j ∧
        Restarted γ J c b P Y ∧ Joined γ b Z c f P X W Y U ∧
        Captured γ b (lastStart j) U (P 5) ∧
        lastStart j + 8 ≤ 44*j ∧
        Budget 1 (lastStart j+8) (reference γ) ((Z+1)*b) U ∧
        EntropyBudget γ 1 (lastStart j+8) (reference γ) (H*j*b^3) U ∧
        Ent γ (H*j*b^3) (P 5) ∧
        let u := midSamples n (incoming γ (P 5))
        let d := midSamples n (sal γ (P 5))
        (∀ i, |(u i).1| ≤ 1/4 ∧ |Real.log (acousticC γ (u i).1 (d i))| ≤ b/8) ∧
        ∀ {C D : ℝ}, E ≤ D → Recorded γ C L R F M X W → Forward γ C D c b j a u d := by
  obtain ⟨J,G,K,Z,s,η,E,hJ,hG,hK,hZ,hs,hs',hη,hE,go⟩ := traced_combine hg
  obtain ⟨δ,D,hδ,hD,hst⟩ := complete hg hJ
  have hK' := zero_lt_one.trans_le hK
  refine ⟨J,G,K,Z,s,min 1 (min η δ),E,K+2*Z+5*D,hJ,hG,hK,hZ,hs,hs',by positivity,
    hE,by positivity,?_⟩
  intro n j b c f a x y hn hj hc hc' hb hb' hj' hf ha hx hy hx' hy'
  obtain ⟨hc₁,hc₂,hc₃⟩ : c ≤ 1 ∧ c ≤ η ∧ c ≤ δ := by simpa only [le_min_iff] using hc'
  have hb₁ := hb'.trans ((mul_le_of_le_one_left hc.le hs').trans hc₁)
  let data := fun i => Trains.pair ha (hx i) (hy i) (hx' i) (hy' i)
  let L := fun i => (data i).1
  let R := fun i => (data i).2
  obtain ⟨F,M,X,W,P,Y,hi,h,hp,hu,htr,hv,hrec⟩ :=
    go L R hn hj hc hc₂ hb hb' hj' hf
  obtain ⟨U,hsu,he,he'⟩ := hst hj hK' hZ hc hc₁ hb
    ((mul_le_of_le_one_right hc.le hb₁).trans hc₃) h hp hu
  rw [hi] at hsu
  have hle : max (Z*b) (c*b) ≤ (Z+1)*b :=
    max_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le)
      (mul_le_mul_of_nonneg_right (hc₁.trans (le_add_of_nonneg_left hZ.le)) hb.le)
  refine ⟨L,R,fun _ => ⟨rfl,rfl,rfl,rfl⟩,F,M,X,W,P,Y,U,hi,h,hp,hu,hsu,
    htr hsu.last hsu.piece.time,duration hj,(hsu.piece.widen hle).budget,he,he',hv,?_⟩
  intro C D hD hR
  exact hrec hD (fun _ => rfl) (fun _ => rfl) hR




open FinishStrip12 IncidentStrip12

def Grid (γ b c R : ℝ) (n : ℕ) (f : Profile) : Prop :=
  ‖adjacent (S n γ b f)‖ ≤ R*b^6 ∧
  ∀ i, ‖meanJumps (pairs n γ f) i‖/(c*b) ≤ -adjacent (S n γ b f) i

def Error (γ T J : ℝ) (W : Path) : Prop :=
  ∀ φ : Test, IsTest 1 T φ → ∀ B : ℝ, (∀ z, |φ z| ≤ B) →
    (∀ i : Fin 3, |weak 1 T W (fun u => u i) (fun u => flux γ u i) φ| ≤ J*B) ∧
    ((∀ z, 0 ≤ φ z) → weak 1 T W (entropy γ) (fun _ => 0) φ ≤ J*B)

structure EndPiece (γ b a C L : ℝ) (n : ℕ) (U : Path) (f : Profile)
    (q v : Tilt.Plane → ℝ) : Prop where
  sol : Finished γ b C (Q n γ b f) (V n γ b f) (S n γ b f) q v
  start : SliceEq 1 (joined γ b a U q v (S n γ b f) 0) (U 0)
  stop : SliceEq 1 (joined γ b a U q v (S n γ b f) (a+12))
    (fun x => gasState γ (Q n γ b f 0) (V n γ b f 0) (middleInterp (S n γ b f) x))
  stationary : StationaryTrace γ (joined γ b a U q v (S n γ b f) (a+12))
  samples : midSamples n (entropy γ ∘ field γ q v (S n γ b f) 12) = S n γ b f
  error : Error γ (a+12) (L/(n+1:ℝ)) (joined γ b a U q v (S n γ b f))

theorem attach {R : ℝ} (hg : 1 < γ) (hR : 0 < R) :
    ∃ ε C L : ℝ, 0 < ε ∧ 0 < C ∧ 0 < L ∧
    ∀ {n : ℕ} {a b c : ℝ} {U : Path} {f : Profile},
      0 < n → 0 ≤ a → 0 < b → b ≤ c → 0 < c → c ≤ ε →
      Admissible γ 1 (a+8) U → Captured γ b a U f →
      Near 1 (reference γ) (c*b) f → Grid γ b c R n f →
      ∃ q v, EndPiece γ b a C L n U f q v := by
  obtain ⟨η,C,hη,hC,hbuild⟩ := from_trace hg hR
  obtain ⟨δ,L,hδ,hL,hbound⟩ := captured_bound hg
  refine ⟨min η (min δ (min (1/8) (1/R))),C,2*L,by positivity,hC,by positivity,?_⟩
  intro n a b c U f hn ha hb hbc hc hc' hu ht hf g
  obtain ⟨h₁,h₂,h₃,h₄⟩ : c ≤ η ∧ c ≤ δ ∧ c ≤ 1/8 ∧ c ≤ 1/R := by
    simpa only [le_min_iff] using hc'
  obtain ⟨hs,hm,q,v,H,he⟩ := hbuild hn hb hbc hc h₁ hf g.1 g.2
  have hbb := hbc.trans h₃
  have hcb : c*b ≤ c := mul_le_of_le_one_right hc.le (by linarith)
  have hj : ‖adjacent (S n γ b f)‖ ≤ 1 := by
    have hp : b^6 ≤ b := by
      rw [show 6 = 5+1 from rfl,pow_succ]
      exact mul_le_of_le_one_left hb.le (pow_le_one₀ hb.le (by linarith))
    exact g.1.trans ((mul_le_mul_of_nonneg_left (hp.trans hbc) hR.le).trans
      ((le_div_iff₀' hR).mp h₄))
  obtain ⟨hinit,hstop,hstat⟩ := endpoints (U := U) hm H ha
  refine ⟨q,v,H,hinit,hstop,hstat,he,?_⟩
  intro φ hφ B hB
  obtain ⟨hw,hh⟩ := hbound ha hn hb hbb (mul_pos hc hb) (hcb.trans h₂) hf hs hm hj H hu ht hφ hB
  have hle : L*(c*b + ‖adjacent (S n γ b f)‖) ≤ 2*L := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) hL.le
  have hl := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle
    (show 0 ≤ (n:ℝ)+1 by positivity)) ((abs_nonneg _).trans (hB (0,0)))
  exact ⟨fun i => (hw i).trans hl,fun hp => (hh hp).trans hl⟩


/-- No incoming path, transfer solution, trace, outgoing solution or Green
identity is supplied. Only the two grid inequalities are required in order
to attach the final piece. -/
theorem approximation {R : ℝ} (hg : 1 < γ) (hR : 0 < R) :
    ∃ s η Z H C L : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < η ∧ 0 < Z ∧ 0 < H ∧ 0 < C ∧ 0 < L ∧
    ∀ {n j : ℕ} {b c : ℝ} {f : Profile} {a : Strengths n}
      {x y : Fin j → Fin n → ℝ},
      0 < n → 0 < j → 0 < c → c ≤ η → 0 < b → b ≤ s*c → (j:ℝ)*b^2 ≤ s*c →
      Near 1 (reference γ) (c*j*b^3) f →
      ‖a‖ ≤ √c*b → (∀ i, Monotone (x i)) → (∀ i, Monotone (y i)) →
      (∀ i k, x i k ∈ Icc (0:ℝ) (1/2)) → (∀ i k, y i k ∈ Icc (0:ℝ) (1/2)) →
      ∃ (U : Path) (w : Profile),
        SliceEq 1 (U 0) f ∧ Admissible γ 1 (lastStart j+8) U ∧
        Budget 1 (lastStart j+8) (reference γ) (Z*b) U ∧
        EntropyBudget γ 1 (lastStart j+8) (reference γ) (H*j*b^3) U ∧
        Near 1 (reference γ) (c*b) w ∧ Ent γ (H*j*b^3) w ∧
        Captured γ b (lastStart j) U w ∧
        (Grid γ b c R n w → ∃ q v, EndPiece γ b (lastStart j) C L n U w q v) := by
  obtain ⟨J,G,K,Z,s,η,E,H,_,_,_,hZ,hs,hs',hη,_,hH,go⟩ := traced_stitch hg
  obtain ⟨ε,C,L,hε,hC,hL,hattach⟩ := attach hg hR
  refine ⟨s,min η ε,Z+1,H,C,L,hs,hs',lt_min hη hε,by positivity,hH,hC,hL,?_⟩
  intro n j b c f a x y hn hj hc hc' hb hb' hj' hf ha hx hy hx' hy'
  obtain ⟨_,_,_,_,_,_,_,P,_,U,_,_,_,hY,hU,htr,_,hB,hent,he,_⟩ :=
    go hn hj hc (hc'.trans (min_le_left _ _)) hb hb' hj' hf ha hx hy hx' hy'
  have hbc := hb'.trans (mul_le_of_le_one_left hc.le hs')
  exact ⟨U,P 5,hU.piece.start,hU.piece.admissible,hB,hent,hY.final,he,htr,
    hattach hn (by unfold lastStart; positivity) hb hbc hc (hc'.trans (min_le_right _ _))
      hU.piece.admissible htr hY.final⟩

theorem Error.limit {T L : ℝ} {W : ℕ → Path} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (h : ∀ n, Error γ T (L/((m n:ℝ)+1)) (W n)) {φ : Test} (hφ : IsTest 1 T φ) :
    (∀ i : Fin 3, Tendsto (fun n => weak 1 T (W n) (fun u => u i)
      (fun u => flux γ u i) φ) atTop (𝓝 0)) ∧
    ((∀ z, 0 ≤ φ z) → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n, weak 1 T (W n) (entropy γ) (fun _ => 0) φ ≤ e n) := by
  obtain ⟨B,hB⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hm' : Tendsto (fun i => (m i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hm)
  have ht := ((tendsto_const_nhds (x := L)).div_atTop hm').mul_const B
  rw [zero_mul] at ht
  refine ⟨fun i => ?_,fun hp => ⟨_,ht,fun n => (h n φ hφ B hB).2 hp⟩⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n φ hφ B hB).1 i) ht

end Glass.Green12

