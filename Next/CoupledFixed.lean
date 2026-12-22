import Next.ReverseSampler
import Next.RefinedWeights

/-! Couple the actual reverse update without choosing a continuous
branch of fixed points. -/
noncomputable section
open Set Real Metric
namespace Glass

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n k j : ℕ} {K : Set V} {r γ b c C H : ℝ}

theorem coupled_fixed (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (hr : 0 < r) {d : ReverseData k c b} (hd : ReverseConditions γ C H d)
    (w : trialDomain n r K → Weights k c b) (hw : Continuous w)
    (star : Weights k c b × d.domain → CellMeans n) (hs : Continuous star)
    (out : trialDomain n r K → CellMeans n) (ho : Continuous out)
    (move : trialDomain n r K → K) (hm : Continuous move) (j : ℕ) :
    ∃ (x : trialDomain n r K) (y : d.domain),
      move x = (⟨x.val.2,x.property.2⟩ : K) ∧ d.update (w x,y) = y ∧
      x.val.1 = radial r (beforeProjection γ b j x.val.1 (star (w x,y)) (out x)) := by
  let T := trialDomain n r (K ×ˢ d.domain)
  let X : T → trialDomain n r K := fun z => ⟨(z.val.1,z.val.2.1),z.property.1,z.property.2.1⟩
  let Y : T → d.domain := fun z => ⟨z.val.2.2,z.property.2.2⟩
  let W := fun z => (w (X z),Y z)
  have hx : Continuous X :=
    (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.fst).subtype_mk _
  have hy : Continuous Y := continuous_subtype_val.snd.snd.subtype_mk _
  have hW : Continuous W := (hw.comp hx).prodMk hy
  let update := fun z => ((move (X z)).val,(d.update (W z)).val)
  have hu : Continuous update := (continuous_subtype_val.comp (hm.comp hx)).prodMk
    (continuous_subtype_val.comp (hd.2.2.2.1.comp hW))
  obtain ⟨z,hz,he⟩ := joint_fixed (hc.prod hd.2.1) (hv.prod hd.2.2.1) (hn.prod hd.1)
    hr (star ∘ W) (out ∘ X) update (hs.comp hW) (ho.comp hx) hu
    (fun z => ⟨(move (X z)).property,(d.update (W z)).property⟩) γ b j
  exact ⟨X z,Y z,Subtype.ext (congrArg Prod.fst hz),Subtype.ext (congrArg Prod.snd hz),he⟩

end Glass
