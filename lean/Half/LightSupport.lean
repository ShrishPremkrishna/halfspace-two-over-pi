import Half.TwoLights

/-! # Transverse support with two lights -/
namespace Halfspace.Two.Lights
open Real Finset G Y
noncomputable section
variable {h q : ℕ}

lemma two_shift (v : Fin 2 → ℝ) (b : Fin q → ℝ) :
    E (fun x y => |form v b x y|) = shifted b (v 0 - v 1) := by
  have ha : lin v twoA.val = v 0-v 1 := by norm_num [lin,Fin.sum_univ_two,twoA,sg]; ring
  have hb : lin v twoB.val = -(v 0-v 1) := by rw [twoB,lin_neg,ha]
  change (∑ x : Slice 2, shifted b (lin v x.val)) / Fintype.card (Slice 2) = _
  rw [sum_two,slice_card,ha,hb,shifted_neg]
  norm_num [Nat.choose]

lemma balanced (hn : 0 < h) (he : Even h) (v : Fin h → ℝ) (b : Fin q → ℝ)
    (hv : ∑ i, v i = 0) (hd : 1 ≤ dot v v + dot b b) :
    2/3 ≤ E (fun x y => |form v b x y|) := by
  rcases (show h=2 ∨ 4 ≤ h by obtain ⟨j,hj⟩ := he; omega) with hh|hh
  · subst h
    rw [two_shift]
    apply le_trans _ (shifted_lower _ _)
    rw [le_div_iff₀ (by positivity),le_sqrt (by positivity) (by
      exact add_nonneg (sq_nonneg _) (dot_self_nonneg b)),mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [Fin.sum_univ_two] at hv
    rw [dot_self_eq,Fin.sum_univ_two] at hd
    linarith only [hd,sq_nonneg (v 0),sq_nonneg (v 1),congrArg (· ^ 2) hv]
  have h₁ : 2/3 ≤ m0 h := by
    apply le_sqrt_of_sq_le
    have hh' : (4:ℝ) ≤ h := by exact_mod_cast hh
    have h₂ : 1/((h:ℝ)-1)^2 ≤ 1/9 := by
      rw [div_le_iff₀ (by exact sq_pos_of_pos (by linarith) : 0 < ((h:ℝ)-1)^2)]
      nlinarith
    linarith
  apply h₁.trans
  exact (le_mul_of_one_le_right (sqrt_nonneg _)
    (le_sqrt_of_sq_le (by simpa using hd))).trans (form_lower hh he hv b)

lemma even_support (hn : 0 < h) (he : Even h)
    (v : Fin h → ℝ) (u : Fin 2 → ℝ) (b : Fin q → ℝ) (g : Groups v u b)
    (hv : ∑ i, v i = 0) (hu : ∑ i, u i = 0) :
    pn h/3 ≤ (offMean h 2 - 2*h*twoMean h 2/(4*h+2 : ℝ))*δ v u + tieAbs v u b := by
  rw [show δ v u = 0 by simp [δ,μ,hv,hu],mul_zero,zero_add,even_tie he]
  have hn' : 1 ≤ dot v v + dot (Fin.cons (u 0-u 1) b : Fin (q+1) → ℝ) (Fin.cons (u 0-u 1) b) := by
    rw [dot_succ,Fin.cons_zero,Fin.tail_cons]
    have h' := g.unit
    rw [dot_self_eq u, Fin.sum_univ_two] at h'
    rw [Fin.sum_univ_two] at hu
    linarith only [h',congrArg (· ^ 2) hu,sq_nonneg (u 0),sq_nonneg (u 1)]
  have hp := pn_pos h
  linarith only [mul_le_mul_of_nonneg_left (balanced hn he v _ hv hn') hp.le]

lemma merge_lower (he : Odd h) (v : Fin h → ℝ) (z : ℝ) (b : Fin q → ℝ)
    (hv : ∑ i, v i = -z) (hd : dot v v + 2*z^2 + dot b b = 1) :
    5/12 ≤ E (fun x y => |form (Fin.cons (z+z) v : Fin (h+1) → ℝ) b x y|) - z/h := by
  rcases (show h = 1 ∨ 3 ≤ h by obtain ⟨j,hj⟩ := he; omega) with hh|hh
  · subst h
    rw [two_shift,Fin.cons_zero,show (1:Fin 2) = Fin.succ 0 by decide,Fin.cons_succ]
    simp only [Fin.sum_univ_one] at hv
    rw [dot_self_eq,Fin.sum_univ_one,hv] at hd
    rw [hv,Nat.cast_one,div_one,le_sub_iff_add_le]
    apply le_trans _ (shifted_lower _ _)
    rw [le_div_iff₀ (by positivity)]
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hd,sq_nonneg (2*z-5/12)]
  let a := (Fin.cons (z+z) v : Fin (h+1) → ℝ)
  have he' : Even (h+1) := by obtain ⟨j,rfl⟩ := he; exact ⟨j+1,by omega⟩
  have hn : 0 < h+1 := by omega
  have h₁ : (3:ℝ) ≤ h := by exact_mod_cast hh
  have ha : μ a = z/(h+1:ℝ) := by
    simp only [μ,a,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hv,Nat.cast_add,Nat.cast_one]
    ring
  have hz : z/h ≤ 1/4 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < h)]
    nlinarith [dot_self_nonneg v,dot_self_nonneg b]
  have h2 : 1 ≤ dot (G.centered a) (G.centered a) + dot b b := by
    rw [G.centered_norm hn,ha,Nat.cast_add,Nat.cast_one,
      show ((h:ℝ)+1) * (z/(h+1:ℝ))^2 = z^2/(h+1:ℝ) by field_simp]
    have h3 : z^2/(h+1:ℝ) ≤ z^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg z) (Nat.cast_nonneg (α := ℝ) h)]
    unfold a
    rw [dot_succ,Fin.cons_zero,Fin.tail_cons]
    linarith only [hd,h3,sq_nonneg z]
  have h4 := balanced hn he' (G.centered a) b (G.centered_sum hn a) h2
  unfold G.centered at h4
  simp only [centered_form he'] at h4
  change 5/12 ≤ E (fun x y => |form a b x y|) - z/h
  linarith only [h4,hz]

lemma odd_support (hn : 0 < h) (he : Odd h)
    (v : Fin h → ℝ) (u : Fin 2 → ℝ) (b : Fin q → ℝ) (g : Groups v u b)
    (hu : u 0 = u 1) :
    pn (h+1)/2*(5/12) ≤
      (offMean h 2 - 2*h*twoMean h 2/(4*h+2 : ℝ))*δ v u + tieAbs v u b := by
  have hv : ∑ i, v i = -u 1 := by
    have hp := g.perp
    rw [Fin.sum_univ_two,hu] at hp
    linarith
  have hd : dot v v + 2*(u 1)^2 + dot b b = 1 := by
    have hd' := g.unit
    rw [dot_self_eq u,Fin.sum_univ_two,hu] at hd'; linarith
  have hx : (offMean h 2 - 2*h*twoMean h 2/(4*h+2 : ℝ))*δ v u =
      -(pn (h+1)/2)*(u 1/h) := by
    rw [(odd_mean he).1,(odd_mean he).2,δ,μ,μ,hv,Fin.sum_univ_two,hu]
    push_cast
    field_simp
    ring
  rw [hx,odd_tie he,hu]
  have h₁ := mul_le_mul_of_nonneg_left (merge_lower he v (u 1) b hv hd)
    (div_nonneg (pn_pos (h+1)).le (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sub] at h₁
  linarith only [h₁]

end
end Halfspace.Two.Lights
