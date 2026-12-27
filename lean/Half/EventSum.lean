import Half.EventData

/-! # Binomial sums of affine lower bounds -/
namespace Halfspace.Two.Event.Plan
open Real Finset G

def Line.sum (f : ℕ → Line) : ℕ → Line
  | 0 => ⟨0,0,0⟩
  | n+1 =>
    let x := Line.sum f n
    let y := f n
    ⟨x.A+y.A,x.B+y.B,x.C+y.C⟩

def Line.scale (r : ℚ) (x : Line) : Line := ⟨r*x.A,r*x.B,r*x.C⟩

lemma Line.sum_real (f : ℕ → Line) (n : ℕ) (c : ℝ) :
    (Line.sum f n).atReal c = ∑ l ∈ range n, (f l).atReal c := by
  induction n with
  | zero => simp [Line.sum,atReal]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,Line.sum]
    simp only [atReal]; push_cast; ring

lemma Line.scale_real (r : ℚ) (x : Line) (c : ℝ) :
    (x.scale r).atReal c = r*x.atReal c := by
  simp only [scale,atReal]; push_cast; ring

def integrate (n : ℕ) (f : ℚ → Line) :=
  (Line.sum (fun l => (f (2*(l:ℚ)-n)).scale (n.choose l)) (n+1)).scale (1/2^n)

def level {n : ℕ} (x : Cube n) : ℚ := 2*(#{l | x l = true} : ℚ)-n

lemma level_real {n : ℕ} (x : Cube n) : total x = (level x : ℝ) := by
  rw [total,lin_one,level]; push_cast; rfl

lemma integrate_real (n : ℕ) (f : ℚ → Line) (c : ℝ) :
    (integrate n f).atReal c = Ex fun x : Cube n => (f (level x)).atReal c := by
  classical
  let g : ℝ → ℝ := fun a => if h : ∃ u : ℚ, (u:ℝ) = a then (f h.choose).atReal c else 0
  have hg (a : ℚ) : g a = (f a).atReal c := by
    have h : ∃ u : ℚ, (u:ℝ) = (a:ℝ) := ⟨a,rfl⟩
    simp only [g,dite_eq_left h,show h.choose = a by exact_mod_cast h.choose_spec]
  rw [integrate,Line.scale_real,Line.sum_real,Ex]
  simp only [Line.scale_real,← hg,← level_real]
  rw [total_sum]
  push_cast
  ring

def result (p : Plan) (i j k : ℕ) :=
  integrate i fun x => integrate j fun y => integrate k fun z => p.price i j k x y z

def check (p : Plan) (i j k : ℕ) : Bool :=
  let l := p.result i j k
  p.valid i j k && decide (0 < l.A ∧ |l.B| ≤ l.C ∧
    63662*((i:ℚ)+4*j+9*k+p.t^2) < 100000*l.A^2)

lemma checked {p : Plan} {i j k : ℕ} (hp : p.check i j k = true) (c : ℝ) :
    √(((i:ℝ)+4*j+9*k+(p.t:ℝ)^2)*(2/π)) <
      Ex fun x : Cube i => Ex fun y : Cube j => Ex fun z : Cube k =>
        (p.price i j k (level x) (level y) (level z)).atReal c := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
  let l := p.result i j k
  have hA : 0 < (l.A:ℝ) := by exact_mod_cast ha
  have hB : |(l.B:ℝ)| ≤ (l.C:ℝ) := by exact_mod_cast hb
  have hC : 63662*((i:ℝ)+4*j+9*k+(p.t:ℝ)^2) < 100000*(l.A:ℝ)^2 := by exact_mod_cast hc
  have hπ : 2/π ≤ 63662/100000 := by
    rw [div_le_iff₀ pi_pos]; linarith only [pi_gt_d20]
  have hs : √(((i:ℝ)+4*j+9*k+(p.t:ℝ)^2)*(2/π)) < (l.A:ℝ) := by
    apply (Real.sqrt_lt' hA).mpr
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hπ (by positivity)) (by linarith only [hC])
  have hl : (l.A:ℝ) ≤ l.atReal c := by
    have h := mul_le_mul_of_nonneg_right hB (abs_nonneg c)
    rw [← abs_mul] at h
    unfold Line.atReal
    linarith only [h,neg_le_abs ((l.B:ℝ)*c)]
  apply hs.trans_le
  unfold l result at hl
  simp only [integrate_real] at hl
  exact hl

end Halfspace.Two.Event.Plan
