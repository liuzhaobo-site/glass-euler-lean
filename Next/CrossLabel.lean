import Next.LabelSpace
import Next.LabelInverse

noncomputable section
namespace Glass.Tilt

def flowX (F : Labels) (i : Bool) (p : ℝ × ℝ) := p.2 + (F i p).1
def crossLabel (F : Labels) (i : Bool) (p : ℝ × ℝ) :=
  foot (fun y => (F (!i) (p.1,y)).1) (flowX F i p)
def localArgs (F : Labels) (i : Bool) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (flowX F i p,(F i p).2,(F (!i) (p.1,crossLabel F i p)).2)

variable {F G : Labels} {M : ℝ}

theorem flowX_cont (F : Labels) (i : Bool) : Continuous (flowX F i) :=
  continuous_snd.add (F i).continuous.fst

theorem admissible.cross_cont (h : admissible M F) (i : Bool) :
    Continuous (crossLabel F i) := by
  have hf := foot_cont (D := fun t x => (F (!i) (t,x)).1)
    (fun t x y => (h (!i) t x y).1)
    (fun x => ((F (!i)).continuous.comp (continuous_id.prodMk continuous_const)).fst)
  exact hf.comp (continuous_fst.prodMk (flowX_cont F i))

theorem admissible.args_cont (h : admissible M F) (i : Bool) :
    Continuous (localArgs F i) :=
  (flowX_cont F i).prodMk ((F i).continuous.snd.prodMk
    ((F (!i)).continuous.comp (continuous_fst.prodMk (h.cross_cont i))).snd)

theorem admissible.meet (h : admissible M F) (i : Bool) (p : ℝ × ℝ) :
    flowX F (!i) (p.1,crossLabel F i p) = flowX F i p :=
  foot_exact (D := fun y => (F (!i) (p.1,y)).1) (fun x y => (h (!i) p.1 x y).1) _

theorem admissible.flow_lip (h : admissible M F) (i : Bool) (t x y : ℝ) :
    |flowX F i (t,x) - flowX F i (t,y)| ≤ 3/2*|x-y| := by
  simp only [flowX]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith only [(h i t x y).1])

theorem admissible.cross_lip (h : admissible M F) (i : Bool) (t x y : ℝ) :
    |crossLabel F i (t,x)-crossLabel F i (t,y)| ≤ 3*|x-y| := by
  have hh := foot_bound (D := fun z => (F (!i) (t,z)).1)
    (fun u v => (h (!i) t u v).1) (flowX F i (t,x)) (crossLabel F i (t,y))
  change |crossLabel F i (t,x)-crossLabel F i (t,y)| ≤
    2*|flowX F i (t,x) - flowX F (!i) ((t,y).1,crossLabel F i (t,y))| at hh
  rw [h.meet] at hh
  linarith only [hh,h.flow_lip i t x y]

theorem flow_distance (F G : Labels) (i : Bool) (p : ℝ × ℝ) :
    |flowX F i p - flowX G i p| ≤ dist F G := by
  rw [flowX,flowX,add_sub_add_left_eq_sub]
  exact (labels_dist F G i p).1

theorem admissible.cross_distance (h : admissible M F) (k : admissible M G) (i : Bool)
    (p : ℝ × ℝ) : |crossLabel F i p-crossLabel G i p| ≤ 4 * dist F G := by
  have hh := foot_bound (D := fun z => (F (!i) (p.1,z)).1)
    (fun x y => (h (!i) p.1 x y).1) (flowX F i p) (crossLabel G i p)
  let q := (p.1,crossLabel G i p)
  change |crossLabel F i p-crossLabel G i p| ≤ 2*|flowX F i p - flowX F (!i) q| at hh
  have ht := abs_sub_le (flowX F i p) (flowX G i p) (flowX F (!i) q)
  have ha := flow_distance G F (!i) q
  rw [dist_comm G F,show flowX G (!i) q = flowX G i p from k.meet i p] at ha
  linarith only [hh,ht,ha,flow_distance F G i p]

end Glass.Tilt
