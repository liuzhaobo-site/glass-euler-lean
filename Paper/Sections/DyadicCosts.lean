import Paper.Sections.LeafAttach
import Paper.Sections.EntryShare

/-! §9.1, (9.2). The outgoing costs of the last assigned generation
are retained for the estimates. They do not enter the truncated update. -/
noncomputable section
open Set
namespace Glass.LeafTable

variable {H : ℝ} {N n : ℕ} {κ : Type}
    {H₀ φ : ℝ → ℝ} {e : DyadicLabel N n ↪ κ} {F : Run H N n κ} {W : Fin (10*N) → ℝ}

def costs (H₀ φ : ℝ → ℝ) (e : DyadicLabel N n ↪ κ)
    (F : Run H N n κ) (W : Fin (10*N) → ℝ) : ℕ → Fin (10*N) → ℝ
  | 0 => W
  | j+1 => if h : j < n+1 then fun u =>
      cellCost j H (meshCenter N u) (meshWidth 0 N)
        (fun _ : Unit => F.d.X (DyadicLabel.indices e ⟨j,h⟩ u))
        (fun _ => bandCost F.a H₀ φ (meshWidth 0 N) (meshCenter N u)) ()
    else fun _ => 0

theorem costs_zero : costs H₀ φ e F W 0 = W := rfl

theorem costs_succ (j : Fin (n+1)) (u : Fin (10*N)) :
    costs H₀ φ e F W (j.val+1) u = cellCost j.val H (meshCenter N u) (meshWidth 0 N)
      (fun _ : Unit => F.d.X (DyadicLabel.indices e j u))
      (fun _ => bandCost F.a H₀ φ (meshWidth 0 N) (meshCenter N u)) () := by
  rw [costs,dite_eq_left j.isLt]

theorem costs_after {j : ℕ} (hj : n+1 < j) : costs H₀ φ e F W j = fun _ => 0 := by
  cases j with
  | zero => omega
  | succ j => rw [costs,dite_eq_right (show ¬j < n+1 by omega)]

def costTable (H₀ φ : ℝ → ℝ) (e : DyadicLabel N n ↪ κ)
    (F : Run H N n κ) (W : Fin (10*N) → ℝ) (j : Fin (n+1)) := costs H₀ φ e F W j.val

def withCosts (H₀ φ : ℝ → ℝ) (e : DyadicLabel N n ↪ κ)
    (F : Run H N n κ) (W : Fin (10*N) → ℝ) : Run H N n κ :=
  { F with W := costTable H₀ φ e F W }

theorem realCosts_of_eq (h : F.W = costTable H₀ φ e F W) :
    RealCosts F H₀ φ (DyadicLabel.indices e) (costs H₀ φ e F W) ∧ F.W 0 = W :=
  ⟨⟨fun j => congrFun h.symm j,fun u j => costs_succ j u⟩,congrFun h 0⟩

theorem withCosts_real :
    RealCosts (withCosts H₀ φ e F W) H₀ φ (DyadicLabel.indices e) (costs H₀ φ e F W) ∧
    (withCosts H₀ φ e F W).W 0 = W :=
  ⟨⟨fun _ => rfl,fun u j => costs_succ j u⟩,rfl⟩

theorem costs_nonneg (hN : 0 < N) (hφ : IsLeafKernel φ) (hW : ∀ u, 0 ≤ W u) :
    ∀ j u, 0 ≤ costs H₀ φ e F W j u := by
  intro j u
  by_cases hj : j ≤ n+1
  · exact (withCosts_real (H₀:=H₀) (φ:=φ) (e:=e) (F:=F) (W:=W)).1.nonneg
      hN hφ hW j hj u
  rw [costs_after (not_le.mp hj)]

private theorem costs_window (hH : 512 ≤ H) (hN : 0 < N)
    (hs : ∀ a, F.d.X (e a) 0 = DyadicLabel.start H a)
    (hv : ∀ a, ∀ t ∈ Icc 0 H, |F.d.X (e a) t - F.d.X (e a) 0 + t| ≤ 1)
    (j : Fin (n+1)) (u : Fin (10*N)) :
    meshCenter N u - meshWidth 0 N ∈
      Icc (F.d.X (DyadicLabel.indices e j u) H) (F.d.X (DyadicLabel.indices e j u) 0) := by
  have hw := mesh_width_pos 0 hN
  have hw' : meshWidth 0 N ≤ 1 := by
    have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    unfold meshWidth
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have he := dyadic_crossing_window (j:=j.val) (Y:=F.d.X (DyadicLabel.indices e j u)) hH
    (center_mem hN u) (hs (DyadicLabel.ofCell j u)) (hv (DyadicLabel.ofCell j u))
  exact ⟨he.2.1.trans (sub_le_sub_left hw' _), (sub_le_self _ hw.le).trans he.1.2⟩

theorem costs_attains (hH : 512 ≤ H) (hN : 0 < N)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ)
    (hs : ∀ a, F.d.X (e a) 0 = DyadicLabel.start H a)
    (hv : ∀ a, StrictAntiOn (F.d.X (e a)) (Icc 0 H) ∧
      ∀ t ∈ Icc 0 H, |F.d.X (e a) t - F.d.X (e a) 0 + t| ≤ 1)
    (j : Fin (n+1)) (u : Fin (10*N)) :
    let w := meshWidth 0 N
    let y := meshCenter N u
    let S := chargeTimes j.val H y w (F.d.X (DyadicLabel.indices e j u))
    ∃ t ∈ S, costs H₀ φ e F W (j.val+1) u = w * bandCost F.a H₀ φ w y t ∧
      ∀ s ∈ S, w * bandCost F.a H₀ φ w y s ≤ costs H₀ φ e F W (j.val+1) u := by
  intro w y S
  rw [costs_succ]
  have cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 H)) :
      ContinuousOn (fun z : Unit × ℝ => f z.2) (univ ×ˢ Icc 0 H) :=
    hf.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  exact (cellCost_max j.val (by linarith : 0 ≤ H) (mesh_width_pos 0 hN)
    (y:=y) (Y:=fun _ : Unit => F.d.X (DyadicLabel.indices e j u))
    (F:=fun _ => bandCost F.a H₀ φ w y) (cont (F.d.lip _).continuousOn)
    (fun _ => (hv (DyadicLabel.ofCell j u)).1)
    (fun _ => costs_window hH hN (e:=e) (F:=F) hs (fun d => (hv d).2) j u)
    (cont (bandCost_continuous F.a hc hφ w y))).2 ()

variable {Ω : Type*} [TopologicalSpace Ω]

theorem costs_continuous (hH : 512 ≤ H) (hN : 0 < N)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (e : DyadicLabel N n ↪ κ)
    (F : Ω → Run H N n κ) (W : Ω → Fin (10*N) → ℝ) (hW : Continuous W)
    (ha : ∀ l, ContinuousOn (fun p : Ω × ℝ => (F p.1).a.X l p.2) (univ ×ˢ Icc 0 H))
    (hm : ∀ l, ContinuousOn (fun p : Ω × ℝ => (F p.1).a.m l p.2) (univ ×ˢ Icc 0 H))
    (hd : ∀ a, ContinuousOn (fun p : Ω × ℝ => (F p.1).d.X (e a) p.2) (univ ×ˢ Icc 0 H))
    (hs : ∀ z a, (F z).d.X (e a) 0 = DyadicLabel.start H a)
    (hv : ∀ z a, StrictAntiOn ((F z).d.X (e a)) (Icc 0 H) ∧
      ∀ t ∈ Icc 0 H, |(F z).d.X (e a) t - (F z).d.X (e a) 0 + t| ≤ 1) :
    Continuous (fun z => costs H₀ φ e (F z) (W z)) := by
  have hpos : 0 ≤ H := by linarith
  have hw := mesh_width_pos 0 hN
  have hX : Continuous (fun z l => (F z).a.X l 0) := by
    apply continuous_pi
    intro l
    exact (ha l).comp_continuous (f:=fun z => (z,0))
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,left_mem_Icc.mpr hpos⟩)
  apply continuous_pi
  rintro (_|j)
  · exact hW
  by_cases hj : j < n+1
  · apply continuous_pi
    intro u
    let a := DyadicLabel.ofCell (⟨j,hj⟩ : Fin (n+1)) u
    simp only [costs,dite_eq_left hj]
    apply cell_cost_continuous (m:=fun z s i => (F z).a.m i s)
      (X:=fun z s i => (F z).a.X i s)
      (g:=fun z => orderedGap (fun i => (F z).a.X i 0))
      (Y:=fun z => (F z).d.X (e a)) (y:=meshCenter N u)
      j hpos hw hc hφ (fun i k => (orderedGap_continuous i k).comp hX)
      hm ha (hd a) (fun z => (hv z a).1)
    intro z
    exact costs_window hH hN (e:=e) (F:=F z) (hs z)
      (fun d => (hv z d).2) ⟨j,hj⟩ u
  · simp only [costs,dite_eq_right hj]
    exact continuous_const

theorem costTable_continuous (hH : 512 ≤ H) (hN : 0 < N)
    (hc : IsCutProfile H₀) (hφ : IsLeafKernel φ) (e : DyadicLabel N n ↪ κ)
    (F : Ω → Run H N n κ) (W : Ω → Fin (10*N) → ℝ) (hW : Continuous W)
    (ha : ∀ l, ContinuousOn (fun p : Ω × ℝ => (F p.1).a.X l p.2) (univ ×ˢ Icc 0 H))
    (hm : ∀ l, ContinuousOn (fun p : Ω × ℝ => (F p.1).a.m l p.2) (univ ×ˢ Icc 0 H))
    (hd : ∀ a, ContinuousOn (fun p : Ω × ℝ => (F p.1).d.X (e a) p.2) (univ ×ˢ Icc 0 H))
    (hs : ∀ z a, (F z).d.X (e a) 0 = DyadicLabel.start H a)
    (hv : ∀ z a, StrictAntiOn ((F z).d.X (e a)) (Icc 0 H) ∧
      ∀ t ∈ Icc 0 H, |(F z).d.X (e a) t - (F z).d.X (e a) 0 + t| ≤ 1) :
    Continuous (fun z => costTable H₀ φ e (F z) (W z)) :=
  continuous_pi fun j => (continuous_apply j.val).comp
    (costs_continuous hH hN hc hφ e F W hW ha hm hd hs hv)

end Glass.LeafTable
