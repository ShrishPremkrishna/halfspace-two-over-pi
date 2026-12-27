import Half.MatrixTest
import Half.MixedNull

/-! # Four ones with three twos at radius .70

There is exactly one triple in the random matching. The quartic form in
the centered lights has the opposite sign from the general case, and is
bounded by its extremum at three equal entries. -/
namespace Halfspace.Two.Three
open Halfspace.G Finset Sample Halfspace.Two.Count Real Edge
noncomputable section

section Four
variable (a : Fin 4 → ℝ) (ha : ∑ i, a i = 0)
include ha

/-- Three pair sums determine a centered quadruple. -/
lemma pair_sums : let u := a 0+a 1; let v := a 1+a 2; let w := a 2+a 0
    dot a a = u^2+v^2+w^2 ∧ cube a = -3*(u*v*w) ∧
    quart a = (u^2+v^2+w^2)^2/4+(u^2*v^2+v^2*w^2+w^2*u^2) := by
  intro u v w
  have h3 : a 3 = -(a 0+a 1+a 2) := by
    simp only [Fin.sum_univ_four] at ha; linarith
  simp only [dot,cube,quart,Fin.sum_univ_four,h3,u,v,w]
  refine ⟨?_,?_,?_⟩ <;> ring

lemma quart_le : quart a ≤ 7/12*dot a a^2 := by
  obtain ⟨h1,-,h3⟩ := pair_sums a ha
  rw [h1,h3]
  generalize a 0+a 1 = u
  generalize a 1+a 2 = v
  generalize a 2+a 0 = w
  linarith only [sq_nonneg (u^2-v^2),sq_nonneg (v^2-w^2),sq_nonneg (w^2-u^2)]

lemma cube_le (c : ℝ) : c*cube a ≤ 2/5*c^2*dot a a+5/24*dot a a^2 := by
  obtain ⟨h1,h2,-⟩ := pair_sums a ha
  rw [h1,h2]
  generalize a 0+a 1 = u
  generalize a 1+a 2 = v
  generalize a 2+a 0 = w
  have h1 := sq_nonneg (c*u+5/4*(v*w))
  have h2 := sq_nonneg (c*v+5/4*(w*u))
  have h3 := sq_nonneg (c*w+5/4*(u*v))
  linarith only [h1,h2,h3,sq_nonneg (u^2-v^2),sq_nonneg (v^2-w^2),sq_nonneg (w^2-u^2)]

lemma light_bound (c : ℝ) :
    variance a c 4 2 0 4 ≤ (4/9+5/9)*dot a a^2+(4/3+16/15)*c^2*dot a a := by
  have h1 := quart_le a ha
  have h2 := cube_le a ha c
  have he : variance a c 4 2 0 4 =
      -1/3*dot a a^2+4/3*quart a+4/3*c^2*dot a a+8/3*(c*cube a) := by
    simp only [variance,pairs,Marked.four]
    norm_num
    ring
  rw [he]
  linarith only [h1,h2]

end Four

lemma ratio_two : Count.ratio 2 4 = 1/7 := by
  rw [ratio_step 0 (by norm_num) (by decide),ratio_one (by norm_num) (by decide)]
  norm_num

lemma ratio_three : Count.ratio 3 4 = 1/6 := by
  rw [ratio_step 1 (by norm_num) (by decide),ratio_two]
  norm_num

lemma moments : t₁ 3 4 = 1 ∧ t₂ 3 4 = 1 := by
  have h1 : t₁ 3 4 = 1 := by rw [t₁,ratio_three]; norm_num
  refine ⟨h1,?_⟩
  rw [t₂,h1]; norm_num

lemma tie : tieMass 3 4 = 3/16 := by
  have h0 := tie_zero (m := 4) (by decide)
  have h1 := ratio_one (m := 4) (by norm_num) (by decide)
  have h2 := ratio_two
  have h3 := ratio_three
  have p1 : 0 < tieMass 1 4 := tie_pos (by norm_num) (by decide)
  have p2 : 0 < tieMass 2 4 := tie_pos (by norm_num) (by decide)
  have p3 : 0 < tieMass 3 4 := tie_pos (by norm_num) (by decide)
  rw [Count.ratio] at h1 h2 h3
  norm_num at h1 h2 h3
  rw [h0,show Y.pn 4 = 3/8 by norm_num [Y.pn,Nat.choose],sub_eq_iff_eq_add,div_eq_iff p1.ne'] at h1
  rw [sub_eq_iff_eq_add,div_eq_iff p2.ne'] at h2
  rw [sub_eq_iff_eq_add,div_eq_iff p3.ne'] at h3
  linarith

/-- The scalar comparison in the four energies. -/
lemma scalar {A B W F : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hs : A+B+W+F = 1) :
    let l := F+A+4/3*B+4/3*W
    let u := l^2+(1/3*B^2+4*(4/3*W)*B)+(A^2+12/5*(4/3*W)*A)+4/9*A*B
    (17.2857:ℝ) ≤ 17+(3*1.65^2*l-u)/(4*1.65^3)-0.1021*(1+W)/2 := by
  intro l u
  have e (x : ℝ) : x*(A+B+W+F) = x := by rw [hs,mul_one]
  have hl : l = l*(A+B+W+F) := (e l).symm
  have h2 : (A+B+W+F)^2 = 1 := by rw [hs,one_pow]
  have k := e W
  have hd : 17+(3*1.65^2*l-u)/(4*1.65^3)-0.1021*(1+W)/2-17.2857 =
      -0.2857*(A+B+W+F)^2+3/(4*1.65)*(l*(A+B+W+F))-u/(4*1.65^3)-
        0.05105*((A+B+W+F)^2+W*(A+B+W+F)) := by
    rw [h2,k,← hl]; ring
  rw [← sub_nonneg,hd]
  unfold u l
  norm_num
  linarith only [h2,k,mul_nonneg hA hB,mul_nonneg hA hW,mul_nonneg hB hW,mul_nonneg hA hF,
    mul_nonneg hB hF,mul_nonneg hW hF,sq_nonneg A,sq_nonneg B,sq_nonneg W,
    sq_nonneg F,sq_nonneg (B-W)]

theorem win : MixedAt 3 4 0.7 := by
  have he4 : Even 4 := by decide
  have hp : tieMass 3 4 = 3/16 := tie
  have hm : twoMean 3 4 = tieMass 3 4*17 := by
    rw [mean_eq (by norm_num) (by norm_num) he4,ratio_three]; norm_num
  have hsl : SlopeBound 3 4 (√2*(tieMass 3 4*17.2857-tieMass 3 4*17)) := by
    intro q v u b g
    have en := g.energy (by norm_num) (by norm_num)
    push_cast at en
    have hsc := scalar (A := dot (centered u) (centered u)) (B := dot (centered v) (centered v))
      (W := δ v u^2*(3/4)) (F := dot b b) (dot_self_nonneg _) (dot_self_nonneg _) (by positivity)
      (dot_self_nonneg _) (by linarith only [en])
    dsimp only at hsc
    have hb := integrated_bound (h := 3) (m := 4) (by norm_num) (by norm_num) he4 v u b
      (show (0:ℝ) < 1.65 by norm_num)
    rw [moments.1,moments.2] at hb
    dsimp only at hb
    have hh := absorb (centered v) (by norm_num) (centered_sum (by norm_num) v) (δ v u)
      (-2) 1 1 2 (by norm_num [Data.g,Data.disjoint,pairs,Marked.four])
    have hl := light_bound (centered u) (centered_sum (by norm_num) u) (δ v u)
    norm_num [Data.diag,Data.mix,Data.g,Data.disjoint,pairs,Marked.four] at hh
    have hdr := drift_price (D := 0.1021) (x := 1/6) (k := 3/4) (by norm_num) (by norm_num)
      (by norm_num) (δ v u)
    have hc := combine (Z := 17.2857) (d := 17) (p := tieMass 3 4) (Y := tieAbs v u b)
      (E := 3*1.65^2*first (centered v) (centered u) b (δ v u) 1-
        integrated (centered v) (centered u) b (δ v u) 1 1)
      (show (0:ℝ) < 1.65 by norm_num) (by rw [hp]; norm_num) hb hdr ?_
    · apply hc.trans
      apply le_of_eq
      have hdd := drift_eq (h := 3) (m := 4) (by norm_num) (by norm_num) he4
      rw [ratio_three] at hdd
      rw [hdd]
      push_cast
      ring
    · apply le_trans hsc
      have hk : 1+δ v u^2*(3/4) = 1+δ v u^2*(3/4) := rfl
      apply sub_le_sub _ le_rfl
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_right _ (by norm_num)
      have hf : first (centered v) (centered u) b (δ v u) 1 =
          dot b b+dot (centered u) (centered u)+4/3*dot (centered v) (centered v)+
            4/3*(δ v u^2*(3/4)) := by
        simp only [Sample.first,mh,ml,pairs]; push_cast; ring
      have hi : integrated (centered v) (centered u) b (δ v u) 1 1 =
          first (centered v) (centered u) b (δ v u) 1^2+
          variance (centered v) (δ v u) (-2) 1 1 2+variance (centered u) (δ v u) 4 2 0 4+
          4/9*dot (centered u) (centered u)*dot (centered v) (centered v) := by
        simp only [integrated,heavyV,lightV,coupled,pairs]
        push_cast
        norm_num
      rw [hi,hf]
      linarith only [hh,hl]
  have hw : √((4*(3:ℕ)+(4:ℕ)+(1/√2)^2)*(2/π)) <
      twoMean 3 4+1/√2*(√2*(tieMass 3 4*17.2857-tieMass 3 4*17)) := by
    rw [div_pow,one_pow,sq_sqrt (by norm_num),← mul_assoc,div_mul_cancel₀ _ (by positivity),
      hm,one_mul,hp]
    rw [sqrt_lt' (by norm_num)]
    have hπ : 2/π ≤ (2:ℝ)/3.14159265358 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20])
    norm_num
    linarith
  intro q
  exact mixed_radial_at (by norm_num) (by norm_num) (length_le le_rfl) hsl hw

end
end Halfspace.Two.Three
