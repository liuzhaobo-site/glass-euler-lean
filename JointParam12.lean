import IssuedParam12
import JointInput12

/-! All location vectors and all reverse variables stay in one product.
The marker update depends on the whole product and no fixed point is
chosen before applying the reverse update. -/
noncomputable section
open Set Filter Real MeasureTheory Metric
open scoped Topology ENNReal
namespace Glass.Green12
open New12 New12.Trains Relay12 Stitch12 IncidentStrip12

variable {γ b c J G K Z C D R V H B L w e : ℝ} {n j N : ℕ} {f : Profile}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}

abbrev Coupled (n j : ℕ) (c b : ℝ) (A : Set E) :=
  ↥(trialDomain n (√c*b) (blocks n j ×ˢ A))

def readLocations (z : ↥(blocks n j ×ˢ A)) : Locations j n :=
  locationHomeo n j ⟨z.val.1,z.property.1⟩

omit [NormedSpace ℝ E] in
theorem readLocations_continuous :
    Continuous (readLocations (n := n) (j := j) (A := A)) :=
  (locationHomeo n j).continuous.comp (continuous_subtype_val.fst.subtype_mk _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem readLocations_surjective (h : A.Nonempty) :
    Function.Surjective (readLocations (n := n) (j := j) (A := A)) := by
  obtain ⟨a,ha⟩ := h
  intro y
  let z := (locationHomeo n j).symm y
  exact ⟨⟨(z.val,a),z.property,ha⟩,(locationHomeo n j).apply_symm_apply y⟩

def parameters (x : Coupled n j c b A) : ↥(blocks n j ×ˢ A) := ⟨x.val.2,x.property.2⟩
def places (x : Coupled n j c b A) := readLocations (parameters x)
def aux (x : Coupled n j c b A) : A := ⟨x.val.2.2,x.property.2.2⟩

def combinedMove (y : Coupled n j c b A → Locations j n) (v : Coupled n j c b A → A)
    (x : Coupled n j c b A) : ↥(blocks n j ×ˢ A) :=
  ⟨(((locationHomeo n j).symm (y x)).val,(v x).val),
    ((locationHomeo n j).symm (y x)).property,(v x).property⟩

omit [NormedSpace ℝ E] in
theorem combinedMove_continuous {y : Coupled n j c b A → Locations j n}
    {v : Coupled n j c b A → A} (hy : Continuous y) (hv : Continuous v) :
    Continuous (combinedMove y v) :=
  ((continuous_subtype_val.comp ((locationHomeo n j).symm.continuous.comp hy)).prodMk
    (continuous_subtype_val.comp hv)).subtype_mk _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem marker_eq (y : Coupled n j c b A → Locations j n)
    (v : Coupled n j c b A → A) (x : Coupled n j c b A) :
    y x = readLocations (combinedMove y v x) :=
  ((locationHomeo n j).apply_symm_apply _).symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem combinedMove_fixed (y : Coupled n j c b A → Locations j n)
    (v : Coupled n j c b A → A) (x : Coupled n j c b A) :
    combinedMove y v x = parameters x ↔ y x = places x ∧ v x = aux x := by
  constructor
  · intro h
    exact ⟨(marker_eq y v x).trans (congrArg readLocations h),
      Subtype.ext (congrArg (fun z : ↥(blocks n j ×ˢ A) => z.val.2) h)⟩
  rintro ⟨hy,hv⟩
  apply Subtype.ext
  apply Prod.ext
  · change ((locationHomeo n j).symm (y x)).val = _
    rw [hy]
    rfl
  exact congrArg Subtype.val hv

/-- Only a common fixed input must carry a reverse path. Its actual
terminal state uses the same entropy profile whose derivative is tested. -/
structure BackUpdate (γ b c R V H B L w e : ℝ) (n j N : ℕ)
    (A : Set E) (y : Coupled n j c b A → Locations j n)
    (u : Coupled n j c b A → Fin (n+1) → ℝ × ℝ) where
  move : Coupled n j c b A → A
  cont : Continuous move
  z : Coupled n j c b A → ℝ → ℝ
  samples : Continuous (fun x => midSamples n (z x))
  k : ℕ
  kpos : 0 < k
  atFixed : ∀ x, y x = places x → move x = aux x →
    ∃ (Y : Path) (q v : ℝ), SliceEq 1 (Y 0) (const (reference γ)) ∧
      TransportTrial γ H V L (B*V) (reverseError w N e) (reference γ) Y ∧
      SliceEq 1 (Y H) (fun t => gasState γ q v (z x t)) ∧
      Differentiable ℝ (z x) ∧ Antitone (z x) ∧
      eVariationOn (z x) univ ≤ ENNReal.ofReal (R*b^6) ∧
      ∀ i : Fin (10*(n+1)*k), ∀ t ∈ meshCell n k i.val, t ∈ Set.Ioo 0 1 →
        meshWeights k c b (meanJumps (u x)) i / meshWidth n k ≤ -deriv (z x) t

theorem coupled_data (hg : 1 < γ) (hn : 0 < n) (hA : IsCompact A) (hv : Convex ℝ A) (ha : A.Nonempty)
    (y : Coupled n j c b A → Locations j n)
    (run : ∀ x : Coupled n j c b A, Issued γ b c J G K Z j f x.val.1 (places x))
    (hy : Continuous y) (hu : Continuous (fun x => pairs n γ ((run x).P 5)))
    (hs : Continuous (fun x => IncidentStrip12.ent n γ ((run x).P 5)))
    (hr : ∀ x, y x = places x → (run x).recorded C)
    (rev : BackUpdate γ b c R V H B L w e n j N A y (fun x => pairs n γ ((run x).P 5))) :
    HasJointData γ b c J G K Z C D R V H B L w e n j N f := by
  obtain ⟨hcompact,hconvex,hne⟩ := blocks_geometry n j
  refine ⟨(Fin j → (Fin n → ℝ) × (Fin n → ℝ)) × E,inferInstance,inferInstance,
    blocks n j ×ˢ A,⟨⟨hcompact.prod hA,hconvex.prod hv,
    hne.prod ha,readLocations,readLocations_continuous,readLocations_surjective ha,
    combinedMove y rev.move,combinedMove_continuous hy rev.cont,
    (fun x => midSamples n (rev.z x)),rev.samples,run,hu,hs,rev.k,rev.kpos,y,marker_eq y rev.move,
    fun x _ hx => hr x hx,?_⟩⟩⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := (combinedMove_fixed y rev.move x).mp hx
  obtain ⟨Y,q,v,hi,ht,he,hz⟩ := rev.atFixed x h₁ h₂
  have h := gas_samples hg hn he
  exact ⟨Y,hi,ht,h.1,h.2.symm,rev.z x,rfl,hz⟩


/-- No shooting map is selected by solving individual fixed point problems.
A single five-pass solver is fixed before requiring its stability on the full
domain. For the resulting actual incoming family, only the reverse update
remains to be supplied. -/
theorem joint_param (hg : 1 < γ) (hZ : 0 < Z) :
    ∃ J G K s η : ℝ, 1 ≤ J ∧ 1 ≤ G ∧ 1 ≤ K ∧ 0 < s ∧ s ≤ 1 ∧ 0 < η ∧
    ∀ {b c : ℝ}, 0 < c → c ≤ η → 0 < b → b ≤ s*c →
    ∃ solver : FiveSolver γ J G c b,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
      {n j : ℕ} {C : ℝ} {f : Profile}, IsCompact A → Convex ℝ A → A.Nonempty →
      0 < n → 0 < j → (j:ℝ)*b^2 ≤ s*c → Near 1 (reference γ) (c*j*b^3) f →
      ParamLaunch (Coupled n j c b A) γ Z C c b n → solver.Stable (Coupled n j c b A) →
      ∃ (y : Coupled n j c b A → Locations j n)
        (run : ∀ x : Coupled n j c b A, Issued γ b c J G K Z j f x.val.1 (places x)),
        Continuous y ∧ Continuous (fun x => pairs n γ ((run x).P 5)) ∧
        Continuous (fun x => IncidentStrip12.ent n γ ((run x).P 5)) ∧
        (∀ x, y x = places x → (run x).recorded C) ∧
        ∀ {D R V H B L w e : ℝ} {N : ℕ},
        BackUpdate γ b c R V H B L w e n j N A y (fun x => pairs n γ ((run x).P 5)) →
        HasJointData γ b c J G K Z C D R V H B L w e n j N f := by
  obtain ⟨J,G,K,s,η,hJ,hG,hK,hs,hs',hη,go⟩ := issued_param hg hZ
  refine ⟨J,G,K,s,η,hJ,hG,hK,hs,hs',hη,?_⟩
  intro b c hc hc' hb hb'
  obtain ⟨solver,solve⟩ := go hc hc' hb hb'
  refine ⟨solver,?_⟩
  intro E _ _ A n j C f hA hv ha hn hj hj' hf hp ht
  let u := fun x : Coupled n j c b A => x.val.1
  have hu : Continuous u := continuous_subtype_val.fst
  have hx : Continuous (places (n := n) (j := j) (c := c) (b := b) (A := A)) :=
    readLocations_continuous.comp (continuous_subtype_val.snd.subtype_mk _)
  have hstrength (x : Coupled n j c b A) : ‖u x‖ ≤ √c*b := by
    have h := mem_closedBall.mp x.property.1
    simpa only [dist_zero_right] using h
  obtain ⟨y,run,hy,hu',he,hr⟩ := solve u places hn hj hj' hf hu hx hstrength hp ht
  refine ⟨y,run,hy,hu',he,hr,?_⟩
  intro D R V H B L w e N hrev
  exact coupled_data hg hn hA hv ha y run hy hu' he hr hrev

end Glass.Green12
