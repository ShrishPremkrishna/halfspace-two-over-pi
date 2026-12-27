import Half.LightWin

/-! # Four light signs and an odd number of heavy signs

Each exceptional position gives a balanced (h+1)-slice. All four
absolute means have a common lower bound from the centered heavy
coefficients. Concentrating the excess in one row gives a half. -/
namespace Halfspace.Two.FourOdd
open Real Finset G Y
noncomputable section
variable {h q : ℕ}

lemma concentrate (u c : Fin 4 → ℝ) (f : ℝ) (hf : 0 ≤ f)
    (hu : ∀ i, f ≤ u i) (hc : ∀ i, |c i| ≤ u i)
    (hn : 1 ≤ (∑ i, c i^2)/4 + 3*f^2) : 2 ≤ ∑ i, u i := by
  let S := ∑ i, u i
  have hS : 4*f ≤ S := by simpa using sum_le_sum (s := univ) (fun i _ => hu i)
  have h1 (i) : c i^2 ≤ (S-2*f)*(u i-f) + f^2 := by
    have hl := single_le_sum (s := univ) (f := fun j => u j-f)
      (fun j _ => sub_nonneg.mpr (hu j)) (mem_univ i)
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    change u i-f ≤ S-(↑(4:ℕ):ℝ)*f at hl
    push_cast at hl
    linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (hu i)),
      pow_le_pow_left₀ (abs_nonneg _) (hc i) 2,sq_abs (c i)]
  have h2 := sum_le_sum (s := univ) fun i _ => h1 i
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h2
  push_cast at h2
  change 2 ≤ S
  have h3 : 4 ≤ S^2 := by
    unfold S at *
    linarith only [hn,h2,mul_le_mul_of_nonneg_right hS hf]
  nlinarith only [hf,hS,h3]

def row (v : Fin h → ℝ) (b : Fin q → ℝ) (w : ℝ) :=
  E (fun x y => |form (Fin.cons w v : Fin (h+1) → ℝ) b x y|)

lemma row_bounds (hh : 3 ≤ h) (he : Odd h) (v : Fin h → ℝ) (b : Fin q → ℝ) (w : ℝ) :
    |w-μ v| ≤ row v b w ∧
    √((dot (G.centered v) (G.centered v) + dot b b)/3) ≤ row v b w := by
  let a := (Fin.cons w v : Fin (h+1) → ℝ)
  have hn : 0 < h := by omega
  have he' : Even (h+1) := by obtain ⟨j,rfl⟩ := he; exact ⟨j+1,by omega⟩
  have ha : μ a = (w+h*μ v)/(h+1:ℝ) := by
    simp only [μ,a,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.cast_add,Nat.cast_one]
    field_simp
  have hrow : row v b w = E (fun x y => |form (G.centered a) b x y|) := by
    unfold G.centered; simp only [centered_form he']; rfl
  rw [hrow]
  constructor
  · have h1 : E (fun x y => form (G.centered a) b x y * sg (x.val 0)) = w - μ v := by
      rw [E_sm]
      simp only [form,Ex_mul_right,Ex_add,Ex_const,free_zero,add_zero,
        slice_mix he' (G.centered_sum (by omega) a),G.centered,ha]
      rw [show a 0 = w from Fin.cons_zero ..]
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring
    rw [← h1,abs_le]
    constructor
    · rw [neg_le]
      have h2 := E_mono (f := fun x y => -(form (G.centered a) b x y * sg (x.val 0)))
        (g := fun x y => |form (G.centered a) b x y|) (fun x y => by
          simpa only [abs_mul,abs_sg,mul_one] using
            neg_le_abs (form (G.centered a) b x y * sg (x.val 0)))
      simpa only [E_neg] using h2
    · apply E_mono
      intro x y
      simpa only [abs_mul,abs_sg,mul_one] using
        le_abs_self (form (G.centered a) b x y * sg (x.val 0))
  · refine le_trans ?_ (form_lower (by omega) he' (G.centered_sum (by omega) a) b)
    have h3 : dot (G.centered v) (G.centered v) ≤ dot (G.centered a) (G.centered a) := by
      rw [G.centered_norm hn,G.centered_norm (by omega : 0 < h+1),ha]
      unfold a
      rw [dot_succ,Fin.cons_zero,Fin.tail_cons]
      push_cast
      field_simp
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sq_nonneg (w-μ v))]
    have h4 : (3:ℝ) ≤ h := by exact_mod_cast hh
    have h5 : 1/3 ≤ (1-1/((↑(h+1:ℕ):ℝ)-1)^2)/2 := by
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      nlinarith
    unfold m0
    rw [← sqrt_mul (by linarith : 0 ≤ (1-1/((↑(h+1:ℕ):ℝ)-1)^2)/2)]
    apply sqrt_le_sqrt
    linarith only [h3,mul_le_mul_of_nonneg_right h5
      (add_nonneg (dot_self_nonneg (G.centered a)) (dot_self_nonneg b))]

end
end Halfspace.Two.FourOdd
