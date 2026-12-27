import Half.LoneSampler

/-! # Law of the one-heavy tie slice and its drift -/
namespace Halfspace.Two.Lone
open Finset Real Y.Matching G
noncomputable section
variable {r n s : ℕ}

def mass (n : ℕ) := Y.pn n * n / (n+2)

lemma heavy_pos (f : Cube 1 → Cube n → ℝ) (he : ∀ x y, f (neg x) (neg y) = f x y) :
    (Ex fun x => Ex (f x)) = Ex (f (fun _ => true)) := by
  let z : Cube 1 := fun _ => true
  have hh : Ex (f (neg z)) = Ex (f z) := by
    rw [← Ex_equiv neg (f (neg z))]
    exact Ex_congr (he z)
  rw [Ex_succ,ex_empty]
  have h1 : (Fin.cons true Fin.elim0 : Cube 1) = z := by funext i; fin_cases i; rfl
  have h2 : (Fin.cons false Fin.elim0 : Cube 1) = neg z := by funext i; fin_cases i; rfl
  rw [h1,h2,hh]
  change _ = Ex (f z)
  ring

lemma pos_total : total (fun _ : Fin 1 => true) = 1 := by
  norm_num [total,lin,sg]

lemma mass_eq :
    (Ex fun y : Cube (r+r+2 : ℕ) => if 2+total y = 0 then 1 else 0) = mass (r+r+2 : ℕ) := by
  have he (y : Cube (r+r+2 : ℕ)) : 2+total y = 0 ↔ #{i | y i = true} = r := by
    rw [total,lin_one]; push_cast
    rw [← Nat.cast_inj (R := ℝ)]
    constructor <;> intro h <;> linarith
  simp only [he, Ex_card]
  have h := Nat.choose_succ_right_eq (r+r+2 : ℕ) r
  rw [show (r+r+2 : ℕ) - r = r+2 by omega] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  rw [Nat.cast_mul,Nat.cast_mul] at h'
  rw [mass,Y.pn,show (r+r+2 : ℕ) / 2 = r+1 by omega]
  field_simp
  push_cast at h' ⊢
  linarith only [h']

lemma value_neg (x : Cube 1) (y : Cube n) : value (neg x) (neg y) = -value x y := by
  simp only [value,total,lin_neg]; ring

lemma drift :
    twoMean 1 (r+r+2 : ℕ) = (((r+r+2 : ℕ):ℝ)+2)*Y.pn (r+r+2 : ℕ) ∧ offMean 1 (r+r+2 : ℕ) = Y.pn (r+r+2 : ℕ) + mass (r+r+2 : ℕ) := by
  have ha : twoMean 1 (r+r+2 : ℕ) = Ex fun y : Cube (r+r+2 : ℕ) => |2+total y| := by
    rw [twoMean,block_formula,heavy_pos]
    · simp only [value,pos_total,mul_one]
    · intro x y; rw [value_neg,abs_neg]
  have hb : offMean 1 (r+r+2 : ℕ) = Ex fun y : Cube (r+r+2 : ℕ) => Real.sign (2+total y) := by
    rw [offMean,block_formula,heavy_pos]
    · simp only [value,pos_total,mul_one,one_mul]
    · intro x y; rw [value_neg,Real.sign_neg,total,lin_neg,neg_mul_neg]; rfl
  have he : Even (r+r+2 : ℕ) := ⟨r+1,by omega⟩
  have h0 : (Ex fun y : Cube (r+r+2 : ℕ) => if total y = 0 then 1 else 0) = Y.pn (r+r+2 : ℕ) := by
    simp only [total,Y.block_zero he,Ex_card,Y.pn]
  have hs : (Ex fun y : Cube (r+r+2 : ℕ) => Real.sign (total y)) = 0 := by
    have h := Ex_equiv neg (fun y : Cube (r+r+2 : ℕ) => Real.sign (total y))
    simp only [total,lin_neg,Real.sign_neg,Ex_neg] at h
    unfold total; linarith
  have hm : (Ex fun y : Cube (r+r+2 : ℕ) => |total y|) = (r+r+2 : ℕ) * Y.pn (r+r+2 : ℕ) := by
    have h := flat_moment (q := 0) (by omega : 0 < (r+r+2 : ℕ)) he
    rw [Y.Ex_join (finSumFinEquiv : Fin (r+r+2 : ℕ) ⊕ Fin 0 ≃ _)] at h
    simpa only [lin_flat,Ex_const,total] using h
  have hw (y : Cube (r+r+2 : ℕ)) :
      |2+total y| = |total y| + 2*Real.sign (total y) + 2*(if total y=0 then 1 else 0) ∧
      Real.sign (2+total y) = Real.sign (total y) + (if total y=0 then 1 else 0) +
        (if 2+total y = 0 then 1 else 0) := by
    rw [total,lin_one]
    set t := #{i | y i = true}
    push_cast
    rcases lt_trichotomy t (r+1) with h|h|h
    · have ht : (t:ℝ) ≤ r := by exact_mod_cast (show t ≤ r by omega)
      have h1 : 2*(t:ℝ) - (r+r+2) < 0 := by linarith
      rcases ht.eq_or_lt with h2|h2
      · rw [abs_of_neg h1,Real.sign_of_neg h1,ite_eq_right h1.ne,
          show 2+(2*(t:ℝ)-(r+r+2))=0 by linarith,ite_eq_left rfl,Real.sign_zero,abs_zero]
        constructor <;> linarith
      have h3 : 2+(2*(t:ℝ)-(r+r+2)) < 0 := by linarith
      rw [abs_of_neg h1,abs_of_neg h3,Real.sign_of_neg h1,Real.sign_of_neg h3,
        ite_eq_right h1.ne,ite_eq_right h3.ne]
      constructor <;> ring
    · rw [h]; push_cast; rw [show 2*((r:ℝ)+1)-(r+r+2)=0 by ring]
      norm_num [Real.sign]
    · have ht : (r:ℝ)+1 < t := by exact_mod_cast h
      have h1 : 0 < 2*(t:ℝ) - (r+r+2) := by linarith
      have h2 : 0 < 2+(2*(t:ℝ)-(r+r+2)) := by linarith
      rw [abs_of_pos h1,abs_of_pos h2,Real.sign_of_pos h1,Real.sign_of_pos h2,
        ite_eq_right h1.ne',ite_eq_right h2.ne']
      constructor <;> ring
  rw [ha,hb,Ex_congr (fun y => (hw y).1),Ex_congr (fun y => (hw y).2)]
  simp only [Ex_add, Ex_mul_left, hm, hs, h0, mass_eq]
  constructor <;> ring

lemma fiber (v : Fin 1 → ℝ) (u : Fin (r+r+2 : ℕ) → ℝ) (b : Fin s → ℝ)
    (y : Cube (r+r+2 : ℕ)) (hy : 2 + total y = 0) :
    avg (fun σ => shifted b (μ v + lin u (shuffle σ y))) =
      support r (centered u) (-δ v u) b := by
  have he (σ : Perm (r+r+2 : ℕ)) :
      μ v + lin u (shuffle σ y) = δ v u + lin (centered u) (shuffle σ y) := by
    rw [show centered u = u - μ u • (fun _ => (1:ℝ)) by ext; simp [centered],
      lin_sub,lin_smul,← total,shuffled_total,δ]
    linarith only [congrArg (μ u * ·) hy]
  simp only [he]
  unfold support
  rw [← ex_avg, ← Ex_const (n := r) (avg _)]
  apply Ex_congr
  intro z
  have ht : total y = total (triple z (neg z) (fun _ : Fin 2 => false)) := by
    rw [triple_total]
    norm_num [sg]
    linarith
  rw [same_avg ht (fun w => shifted b (δ v u + lin (centered u) w))]
  apply avg_congr
  intro σ
  rw [shuffled_lin,triple_lin]
  congr 1
  rw [lin,Fin.sum_univ_two]
  simp only [back,row,layout,Function.comp_def,sg,Bool.false_eq_true,ite_false]
  ring

lemma tie_law (v : Fin 1 → ℝ) (u : Fin (r+r+2 : ℕ) → ℝ) (b : Fin s → ℝ) :
    tieAbs v u b = mass (r+r+2 : ℕ) * support r (centered u) (-δ v u) b := by
  unfold tieAbs
  rw [heavy_pos]
  · have hv : lin v (fun _ => true) = μ v := by simp [lin,sg,μ]
    simp only [value,pos_total,mul_one,hv]
    rw [← ex_shuffle, ← mass_eq, ← Ex_mul_right]
    apply Ex_congr
    intro y
    simp only [shuffled_total]
    by_cases hy : 2+total y = 0
    · simp only [hy,ite_true,one_mul,fiber v u b y hy]
    · simp only [ite_eq_right hy,avg_const,zero_mul]
  · intro x y
    simp only [value_neg,neg_eq_zero,lin_neg,← neg_add,shifted_neg]

lemma slope {q R : ℝ} (hn : 3 < (r+r+2 : ℕ)) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hγ : 0 < gamma (r+r+2 : ℕ) q) (ht : Test (r+r+2 : ℕ) q R) :
    SlopeBound 1 (r+r+2 : ℕ) (mass (r+r+2 : ℕ) * R) := by
  intro s v u b g
  have hen : dot (centered u) (centered u) + dot b b +
      ((r+r+2 : ℕ):ℝ) * (-δ v u)^2 / ((r+r+2 : ℕ)+4 : ℝ) = 1 := by
    have h := g.energy (by decide) (by omega)
    have hv : centered v = 0 := by ext i; fin_cases i; simp [centered,μ]
    rw [hv,dot_zero_left,Nat.cast_one] at h
    rw [neg_sq,mul_comm ((r+r+2 : ℕ):ℝ)]
    rw [mul_one,mul_one,add_comm (4:ℝ),add_zero] at h
    linarith only [h]
  have h := support_test _ (centered_sum (by omega) u) hn _ b hq hq' hγ hen ht
  have hp : 0 < mass (r+r+2 : ℕ) := by unfold mass; have := Y.pn_pos (r+r+2 : ℕ); positivity
  have hd : offMean 1 (r+r+2 : ℕ) - 2*(1:ℕ)*twoMean 1 (r+r+2 : ℕ)/(4*(1:ℝ)+(r+r+2 : ℕ)) = mass (r+r+2 : ℕ) * (2/((r+r+2 : ℕ)+4:ℝ)) := by
    rw [drift.1,drift.2,mass]
    push_cast
    field_simp
    ring
  rw [tie_law,Nat.cast_one,show offMean 1 (r+r+2 : ℕ) - 2*1*twoMean 1 (r+r+2 : ℕ)/(4*1+(r+r+2 : ℕ)) =
    mass (r+r+2 : ℕ) * (2/((r+r+2 : ℕ)+4:ℝ)) by simpa only [Nat.cast_one] using hd]
  rw [abs_neg] at h
  have hh := mul_le_mul_of_nonneg_left (neg_le_abs (δ v u))
    (show 0 ≤ 2/((r+r+2 : ℕ)+4:ℝ) by positivity)
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  simp only [div_eq_mul_inv] at h hh ⊢
  linarith only [h,hh]

theorem win {q R t ρ : ℝ} (hn : 3 < (r+r+2 : ℕ)) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hγ : 0 < gamma (r+r+2 : ℕ) q) (ht : Test (r+r+2 : ℕ) q R)
    (hr : ρ ≤ t)
    (hs : √((4*(1:ℕ)+(r+r+2 : ℕ)+t^2)*(2/π)) < (((r+r+2 : ℕ):ℝ)+2)*Y.pn (r+r+2 : ℕ) + t*(mass (r+r+2 : ℕ) * R)) :
    MixedAt 1 (r+r+2 : ℕ) ρ := by
  apply mixed_radial_at (by decide) (by omega) hr (slope hn hq hq' hγ ht)
  rwa [drift.1]

end
end Halfspace.Two.Lone
