import Half.NullSwitch

/-! # Null switch in grouped coordinates -/
namespace Halfspace.Two
open Real Finset G
noncomputable section
variable {h m q : ℕ}

def grouped (q : ℕ) (d : Fin h → ℝ) (e : Fin m → ℝ) : Fin (h+m+q) → ℝ :=
  Fin.append (Fin.append d e) 0

lemma grouped_dot (d : Fin h → ℝ) (e : Fin m → ℝ) (a : Fin (h+m+q) → ℝ) :
    dot (grouped q d e) a = dot d (front h (front (h+m) a)) + dot e (back h (front (h+m) a)) := by
  rw [grouped,dot_split,front_append,back_append,dot_zero_left,add_zero,
    dot_split,front_append,back_append]

lemma grouped_bound (d : Fin h → ℝ) (e : Fin m → ℝ) (ρ : ℝ)
    (hb : ∀ (x : Cube h) (y : Cube m), (lin d x + lin e y)^2 ≤
      ρ*(dot d d+dot e e)*value x y^2)
    (z : Cube (h+m+q)) :
    lin (grouped q d e) z ^ 2 ≤ ρ*dot (grouped q d e) (grouped q d e)*lin (mixed h m q) z^2 := by
  obtain ⟨⟨w,b⟩,rfl⟩ := (Y.join (finSumFinEquiv : Fin (h+m) ⊕ Fin q ≃ _)).surjective z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Y.join (finSumFinEquiv : Fin h ⊕ Fin m ≃ _)).surjective w
  change lin _ (triple x y b)^2 ≤ _ * lin _ (triple x y b)^2
  rw [lin_mixed,lin_triple,grouped_dot,grouped,front_append,front_append,back_append,back_append,
    lin_zero,add_zero]
  exact hb x y

def Restricted (d : Fin h → ℝ) (e : Fin m → ℝ) (Y : ℝ) : Prop :=
  ∀ {q : ℕ} (v : Fin h → ℝ) (u : Fin m → ℝ) (b : Fin q → ℝ), Groups v u b →
    dot d v + dot e u = 0 →
    Y ≤ (offMean h m - 2*h*twoMean h m/(4*(h:ℝ)+m)) * δ v u + tieAbs v u b

lemma restricted_slope (hh : 0 < h) (hm : 0 < m)
    {d : Fin h → ℝ} {e : Fin m → ℝ} {Y : ℝ} (hy : Restricted d e Y)
    (a : Fin (h+m+q) → ℝ) (hn : dot a a = 1) (ho : dot (mixed h m q) a = 0)
    (hd : dot (grouped q d e) a = 0) : Y ≤ slope (mixed h m q) a := by
  let v := front h (front (h+m) a)
  let u := back h (front (h+m) a)
  let b := back (h+m) a
  have g : Groups v u b := by
    rw [dot_split, dot_split (k := h)] at hn
    rw [dot_mixed] at ho
    exact ⟨hn, ho⟩
  rw [grouped_dot] at hd
  have hl := hy v u b g hd
  rw [← slope_formula hh hm g, tieAbs] at hl
  rw [G.slope, triple_mean (h := h) (k := m), triple_mean (h := h) (k := m) (q := q)
    (fun x => |lin a x| * (if lin (mixed h m q) x = 0 then 1 else 0))]
  simp only [lin_mixed, lin_triple a, Ex_mul_left, Ex_mul_right, Ex_add, mean_lin, Ex_const, add_zero]
  refine hl.trans_eq (congrArg₂ (· + ·) rfl (Ex_congr fun x => Ex_congr fun y => ?_))
  split_ifs <;> simp [shifted, v, u, b]

theorem mixed_null (hh : 0 < h) (hm : 2 ≤ m) (he : Even m)
    (d : Fin h → ℝ) (e : Fin m → ℝ) (hn : 0 < dot d d + dot e e)
    (ho : 2*(∑ i, d i) + ∑ i, e i = 0) (ρ t Y : ℝ)
    (hr : 0 < ρ) (ht : 0 ≤ t) (hg : 0.49*(1+t^2*ρ) ≤ t^2)
    (hb : ∀ (x : Cube h) (y : Cube m), (lin d x + lin e y)^2 ≤
      ρ*(dot d d+dot e e)*value x y^2)
    (hy : Restricted d e Y)
    (hs : √((4*h+m+t^2)*(2/π)) < twoMean h m+t*Y) : MixedAt h m 0.7 := by
  intro q a δ ha hp hd hd' hf
  have hn' : 0 < dot (grouped q d e) (grouped q d e) := by
    rwa [grouped_dot,grouped,front_append,front_append,back_append]
  have ho' : dot (mixed h m q) (grouped q d e) = 0 := by
    rwa [dot_mixed,grouped,front_append,front_append,back_append]
  apply null_switch hn' ho' (mixed_zero hm he) hr ht hg (grouped_bound d e ρ hb)
    (restricted_slope hh (by omega) hy) _ a δ ha hp hd hd' hf
  rw [F,mixed_mean,mixed_norm]
  push_cast
  exact hs

end
end Halfspace.Two
