import Half.TestLight

/-! # Covariance and the largest coordinate of a failing normal -/
namespace Halfspace.Two.Test
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v u : Fin n → ℝ} {δ η y : ℝ}

lemma tied_mono {f g : Cube n → ℝ} (h : ∀ x, lin (vec k) x = 0 → f x ≤ g x) :
    tied k f ≤ tied k g := by
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply Ex_mono
  intro x
  split
  · exact h x ‹_›
  · exact le_rfl

lemma tied_add (k : Fin n → ℤ) (f g : Cube n → ℝ) :
    tied k (fun x => f x + g x) = tied k f + tied k g := by
  unfold tied ties
  rw [← mul_add, ← Ex_add]
  congr 1
  apply Ex_congr
  intro x; split <;> simp

lemma tied_sub (k : Fin n → ℤ) (f g : Cube n → ℝ) :
    tied k (fun x => f x - g x) = tied k f - tied k g := by
  unfold tied ties
  rw [← mul_sub, ← Ex_sub]
  congr 1
  apply Ex_congr
  intro x; split <;> simp

lemma tied_mul (k : Fin n → ℤ) (c : ℝ) (f : Cube n → ℝ) :
    tied k (fun x => c * f x) = c * tied k f := by
  unfold tied ties
  rw [mul_left_comm c]
  congr 1
  rw [← Ex_mul_left]
  apply Ex_congr
  intro x; split <;> simp

def Band (k : Fin n → ℤ) (δ η : ℝ) : Prop :=
  ∀ v, dot (vec k) v = 0 →
    (1-δ)*dot v v ≤ tied k (fun x => lin v x ^ 2) ∧
    tied k (fun x => lin v x ^ 2) ≤ (1+η)*dot v v

lemma Band.polar (hb : Band k δ η) (hv : dot (vec k) v = 0) (hu : dot (vec k) u = 0) :
    dot v u - δ * dot (v+u) (v+u) / 4 - η * dot (v-u) (v-u) / 4 ≤
      tied k (fun x => lin v x * lin u x) := by
  have he : tied k (fun x => lin (v+u) x ^ 2) - tied k (fun x => lin (v-u) x ^ 2) =
      4*tied k (fun x => lin v x * lin u x) := by
    rw [← tied_sub, ← tied_mul]
    congr 1
    funext x
    rw [lin_add, lin_sub]
    ring
  have hlo := (hb (v+u) (by rw [dot_add_right, hv, hu, add_zero])).1
  have hhi := (hb (v-u) (by rw [dot_sub_right, hv, hu, sub_zero])).2
  linarith only [he,hlo,hhi,dot_add_self v u,dot_sub_self v u]

def project (k : Fin n → ℤ) (u : Fin n → ℝ) : Fin n → ℝ :=
  u - (dot (vec k) u / mass k) • vec k

lemma project_perp (hd : 0 < mass k) (u : Fin n → ℝ) : dot (vec k) (project k u) = 0 := by
  rw [project, dot_sub_right, dot_smul_right, ← show mass k = dot (vec k) (vec k) from rfl,
    div_mul_cancel₀ _ hd.ne', sub_self]

lemma project_sq (hd : 0 < mass k) (u : Fin n → ℝ) :
    dot (project k u) (project k u) = dot u u - dot (vec k) u ^ 2 / mass k := by
  conv_lhs => lhs; rw [project]
  rw [dot_sub_left, dot_smul_left, project_perp hd, mul_zero, sub_zero, project,
    dot_sub_right, dot_smul_right, dot_comm u (vec k), div_mul_eq_mul_div, ← sq]

lemma project_dot (h : dot (vec k) v = 0) (u : Fin n → ℝ) :
    dot v (project k u) = dot v u := by
  rw [project, dot_sub_right, dot_smul_right, dot_comm v (vec k), h, mul_zero, sub_zero]

lemma project_lin {x : Cube n} (hx : lin (vec k) x = 0) (u : Fin n → ℝ) :
    lin (project k u) x = lin u x := by rw [project, lin_sub, lin_smul, hx, mul_zero, sub_zero]

lemma Low.max_coord (h : Low k v y) (hd : 0 < mass k) (hb : Band k δ η)
    (hδ : 0 ≤ δ) (i : Fin n) : |v i| < y + max δ η := by
  let e := fun j => if j = i then Real.sign (v i) else 0
  have he : dot e e ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_sign_le (v i)) 2
    simpa [dot_self_eq, e, ite_pow] using hh
  have hu : dot (project k e) (project k e) ≤ 1 := by
    rw [project_sq hd]; exact (sub_le_self _ (by positivity)).trans he
  have hv : dot v (project k e) = |v i| := by
    rw [project_dot h.perp]
    simp [dot, e]
    rw [mul_comm, sign_mul_self']
  have hh := hb.polar h.perp (project_perp hd e)
  have ht : tied k (fun x => lin v x * lin (project k e) x) < y := by
    refine lt_of_le_of_lt (tied_mono ?_) h.self
    intro x hx
    rw [project_lin hx]
    have hx' : |lin e x| ≤ 1 := by simp [lin,e,abs_mul,abs_sg,abs_sign_le]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx')
  have hm := mul_le_mul_of_nonneg_right (le_max_left δ η) (dot_self_nonneg (v+project k e))
  have hn := mul_le_mul_of_nonneg_right (le_max_right δ η) (dot_self_nonneg (v-project k e))
  have hp := mul_le_mul_of_nonneg_left hu (hδ.trans (le_max_left δ η))
  rw [dot_add_self, dot_sub_self, h.unit, hv] at hh
  rw [dot_add_self, h.unit, hv] at hm
  rw [dot_sub_self, h.unit, hv] at hn
  linarith only [ht,hh,hm,hn,hp]

end
end Halfspace.Two.Test
