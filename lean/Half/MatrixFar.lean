import Half.MatrixSigns
import Half.CountBox
import Half.MatrixCorners

/-! # The unbounded cases with at least three twos -/
namespace Halfspace.Two.Form
open Halfspace.G Sample Real Lean.Grind.CommRing Halfspace.Two.Poly Halfspace.Two.Count
noncomputable section
variable {M h p q : ℝ}

lemma fine_three {dn : ℝ} (hM : 3 ≤ M) (hh : h = 3) (hq : 0 < q)
    (hn : ∀ i < 12, 0 ≤ nums c M h p q true dn i) : at_ M h (dn/240) (p/q) := by
  have h2 : 2 ≤ h := by linarith
  have hd : 4*h+2*M = 2*(M+2*h) := by ring
  have hd' : 4*h+6 ≤ 2*(M+2*h) := by linarith
  have hl := loss_nn hd' h2
  have hdp : 0 < 2*(M+2*h) := by linarith
  have gl : 0 < vgl c M h p q := by
    have ht := hn 10 (by norm_num)
    change 0 ≤ vgl c M h p q-c 1 at ht
    simp only [c,Nat.cast_one] at ht ⊢
    linarith
  have gh : 0 < vz M p q := by
    have ht := hn 11 (by norm_num)
    change 0 ≤ vz M p q-c 1 at ht
    simp only [c,Nat.cast_one] at ht ⊢
    linarith
  have n1 : 0 < 2*M-1 := by linarith
  have n3 : 0 < 2*M-3 := by linarith
  have m1 : 0 < M-1 := by linarith
  have s1 : 0 < h-1 := by linarith
  have h0 : 0 < h := by linarith
  have M0 : 0 < M := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [hd,target_eq hd' h2,pair_moments hq.ne',← hd]
    simp only [entries,qa_eq hM h2 hq,qb_eq hM h2 hq,qw_eq hM h2 hq]
    rw [hd]
    have cl {pn pd un um j P u : ℝ} := @cell_nonneg h p q (2*(M+2*h)) (vloss c h (2*(M+2*h)))
      (vtop c (2*(M+2*h))) dn pn pd un um j P u hdp hl hq
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine cl (pn := 2*va c M h p q) n1 (by positivity) ?_ (aa_eq hM h2 hq) ?_
      · exact (mul_div_assoc _ _ _).symm
      · exact_mod_cast hn 0 (by norm_num)
    · refine cl (pn := 2*vb M h p q) s1 (by positivity) ?_ (bb_three hM hq hh) ?_
      · exact (mul_div_assoc _ _ _).symm
      · exact_mod_cast hn 1 (by norm_num)
    · refine cl (pn := 2*vw c M h p) one_pos (by positivity) ?_ (ww_eq hM h2 hq) ?_
      · rw [one_mul]; exact (mul_div_assoc _ _ _).symm
      · exact_mod_cast hn 2 (by norm_num)
    · refine cl one_pos one_pos (pn := 2*q) (un := q) ?_ ?_ ?_
      · field_simp
      · change (1:ℝ) = _; field_simp
      · exact_mod_cast hn 3 (by norm_num)
    · refine cl (pn := va c M h p q*(h-1)+vb M h p q*(2*M-1)) (mul_pos n1 s1) three_pos ?_
        (ab_eq hM h2 hq) ?_
      · field_simp
      · exact_mod_cast hn 4 (by norm_num)
    · refine cl (pn := va c M h p q+vw c M h p*(2*M-1)) n1 (by positivity) ?_
        (aw_eq hM h2 hq gl) ?_
      · field_simp
      · exact_mod_cast hn 5 (by norm_num)
    · refine cl (pn := va c M h p q+(2*M-1)*q) (un := va c M h p q) n1 one_pos ?_ ?_ ?_
      · field_simp
      · rw [mul_one]; exact qa_eq hM h2 hq
      · exact_mod_cast hn 6 (by norm_num)
    · refine cl (pn := vb M h p q+vw c M h p*(h-1)) s1 (by positivity) ?_
        (bw_three hM hq hh gh) ?_
      · field_simp
      · exact_mod_cast hn 7 (by norm_num)
    · refine cl (pn := vb M h p q+(h-1)*q) (un := vb M h p q) s1 one_pos ?_ ?_ ?_
      · field_simp
      · rw [mul_one]; exact qb_eq hM h2 hq
      · exact_mod_cast hn 8 (by norm_num)
    · refine cl (pn := vw c M h p+q) (un := vw c M h p) one_pos one_pos ?_ ?_ ?_
      · field_simp
      · rw [mul_one,one_mul]; exact qw_eq hM h2 hq
      · exact_mod_cast hn 9 (by norm_num)
  · rw [first_eq,second_eq hq.ne',heavy_g_three hM hq hh]
    positivity
  · rw [first_eq,second_eq hq.ne',light_g_eq hM h2 hq]
    positivity

lemma f_frac {n d : ℝ} (hd : 0 < d) (hf : 0 < 4*M+4*h-10-4*(n/d)) :
    Box.f M h (n/d) = fN c M h n d/fD c M h n d ∧ 0 < fD c M h n d := by
  have he : fD c M h n d = d*(4*M+4*h-10-4*(n/d)) := by
    simp only [fD,c]; push_cast; field_simp
  have hn : fN c M h n d = d*(10*M-15-(4*h+6)*(n/d)) := by
    simp only [fN,c]; push_cast; field_simp
  rw [he,hn,mul_div_mul_left _ _ hd.ne']
  exact ⟨rfl,mul_pos hd hf⟩

lemma x_frac {n d : ℝ} (hd : 0 < d) (hf : 0 < Box.den M h (n/d)) :
    Box.x M h (n/d) = xN c M h n d/xD c M h n d ∧ 0 < xD c M h n d := by
  have he : xD c M h n d = d*Box.den M h (n/d) := by
    simp only [xD,Box.den,c]; push_cast; field_simp; ring
  have hn : xN c M h n d = d*(4*(M+2*h-n/d)) := by
    simp only [xN,c]; push_cast; field_simp
  rw [he,hn,mul_div_mul_left _ _ hd.ne']
  exact ⟨rfl,mul_pos hd hf⟩

lemma end_frac {n d : ℝ} (hM : 4 ≤ M) (hh : 3 ≤ h) (hd : 0 < d)
    (hy : -5/2 ≤ n/d ∧ n/d ≤ 5/2) :
    Box.endpt M h (n/d) = eN c M h n d/eD c M h n d ∧ 0 < eD c M h n d := by
  have h1 : 2 ≤ h-1 := by linarith
  have h2 : 2 ≤ h := by linarith
  obtain ⟨e1,p1⟩ := f_frac hd (Box.fd hM h1 hy.2)
  have b1 := Box.stable hM h1 hy
  rw [e1] at b1
  obtain ⟨e2,p2⟩ := f_frac p1 (Box.fd hM h2 b1.2)
  have b2 := Box.stable hM h2 b1
  rw [e2] at b2
  obtain ⟨e3,p3⟩ := x_frac p2 (Box.den_pos hM (show 1 ≤ h by linarith) b2.2)
  rw [Box.endpt,e1,e2,e3]
  have hc : (h-c 1) = h-1 := by simp [c]
  rw [eN,eD,hc]
  exact ⟨rfl,p3⟩

def shift (M h : ℝ) (i : ℕ) : ℝ := if i = 0 then M else if i = 1 then h else 0
lemma shift_nn (hM : 0 ≤ M) (hh : 0 ≤ h) (i : ℕ) : 0 ≤ shift M h i := by
  unfold shift; split_ifs <;> simp [*]

lemma corner_fine {M₀ h₀ n d : ℕ} (hs : corner M₀ h₀ n d = true) (hd : 0 < d)
    (hy : 2*n ≤ 5*d) (hM : (M₀:ℝ) ≤ M) (hh : (h₀:ℝ) ≤ h) (hM' : 5 ≤ M₀) (hh' : 4 ≤ h₀) :
    at_ M h (49*(h+3)/240) (Box.endpt M h ((n:ℝ)/d)) := by
  have h5 : (5:ℝ) ≤ M₀ := by exact_mod_cast hM'
  have h4 : (4:ℝ) ≤ h₀ := by exact_mod_cast hh'
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hy' : 2*(n:ℝ) ≤ 5*d := by exact_mod_cast hy
  obtain ⟨he,hp⟩ := end_frac (M := M) (h := h) (n := n) (d := d) (by linarith) (by linarith) hdp
    ⟨by have : 0 ≤ (n:ℝ)/d := by positivity
        linarith,by rw [div_le_iff₀ hdp]; linarith⟩
  have ht := signs_eval (f := shift (M-M₀) (h-h₀)) hs
    (shift_nn (sub_nonneg.mpr hM) (sub_nonneg.mpr hh))
  have eM : (var M₀ 0).denoteF (shift (M-M₀) (h-h₀)) = M := by
    change (M₀:ℝ)+(M-M₀) = M; ring
  have eh : (var h₀ 1).denoteF (shift (M-M₀) (h-h₀)) = h := by
    change (h₀:ℝ)+(h-h₀) = h; ring
  have ec : ∀ i < 12, 0 ≤ nums c M h (eN c M h n d) (eD c M h n d) false (drift c h) i := by
    intro i hi
    have hr := ht i hi
    change 0 ≤ nums c ((var M₀ 0).denoteF (shift (M-M₀) (h-h₀)))
      ((var h₀ 1).denoteF (shift (M-M₀) (h-h₀)))
      (eN c ((var M₀ 0).denoteF (shift (M-M₀) (h-h₀)))
        ((var h₀ 1).denoteF (shift (M-M₀) (h-h₀))) n d)
      (eD c ((var M₀ 0).denoteF (shift (M-M₀) (h-h₀)))
        ((var h₀ 1).denoteF (shift (M-M₀) (h-h₀))) n d) false
      (drift c ((var h₀ 1).denoteF (shift (M-M₀) (h-h₀)))) i at hr
    rwa [eM,eh] at hr
  have hf := fine_of_signs (by linarith) (by linarith) hp ec
  rw [he]
  rwa [show drift c h = 49*(h+3) by simp only [drift,c]; norm_num] at hf

lemma ratio_nonneg {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m) (he : Even m) :
    0 ≤ Count.ratio h m := by
  have ht := norm₂ hh hm he
  have hp : 0 < tieMass h m := tie_pos hm he
  have h0 : 0 ≤ moment h m 2 := by
    unfold moment
    apply Ex_nonneg; intro x
    apply Ex_nonneg; intro y
    apply mul_nonneg (sq_nonneg _)
    unfold Count.lift zeroAt
    split <;> norm_num
  rw [ht] at h0
  have h1 := nonneg_of_mul_nonneg_right h0 hp
  rw [t₁] at h1
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

lemma fine_win {h m : ℕ} (hh : 2 ≤ h) (hm : 6 ≤ m) (he : Even m) {r : ℝ} (hr : r ≤ 0.7)
    (hf : at_ ((m:ℝ)/2) h (49*(h+3)/240) (Count.ratio h m)) : MixedAt h m r := by
  have hM : 2*((m:ℝ)/2) = m := by ring
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hx := ratio_nonneg (h := h) (by omega) (by omega) he
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [at_,hM] at hf
  obtain ⟨hn,gh,gl⟩ := hf
  have hc : Check h m (1+6/(4*h+m)) (49*(h+3)/240*Count.ratio h m)
      (target h (4*h+m)) 1 := by
    refine ⟨gh,gl,by positivity,by positivity,?_,target_upper hh hm he,?_⟩
    · have hk : (h:ℝ)*m/(4*h+m) ≤ 2*(49*((h:ℝ)+3)/240)^2 := by
        calc (h:ℝ)*m/(4*h+m) ≤ h := by
              rw [div_le_iff₀ (by positivity)]; nlinarith
          _ ≤ _ := by nlinarith only [sq_nonneg ((h:ℝ)-3),h2]
      rw [mul_pow]
      linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg (Count.ratio h m))]
    · exact meets_of_nonneg (by positivity) hn
  intro q
  exact hc.win hh (by omega) he hr

lemma interval_win {h m : ℕ} (hh : 3 ≤ h) (hm : 10 ≤ m) (he : Even m) {r : ℝ} (hr : r ≤ 0.7)
    (h0 : at_ ((m:ℝ)/2) h (49*(h+3)/240) (Box.endpt ((m:ℝ)/2) h 0))
    (h1 : at_ ((m:ℝ)/2) h (49*(h+3)/240) (Box.endpt ((m:ℝ)/2) h (5/2))) : MixedAt h m r := by
  apply fine_win (by omega) (by omega) he hr
  have hb := Box.enclosure he hm (h-3)
  have hc : ((h-3:ℕ):ℝ)+3 = h := by rw [Nat.cast_sub hh]; norm_num
  rw [hc,Nat.sub_add_cancel hh] at hb
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact Fine.between (by positivity) (by unfold ratioC; positivity) h0 h1 hb.1 hb.2

lemma corner_win {M₀ h₀ h m : ℕ} (c0 : corner M₀ h₀ 0 1 = true) (c1 : corner M₀ h₀ 5 2 = true)
    (hM' : 5 ≤ M₀) (hh' : 4 ≤ h₀) (hM : M₀ ≤ m/2) (hh : h₀ ≤ h) (he : Even m) {r : ℝ}
    (hr : r ≤ 0.7) : MixedAt h m r := by
  have h2 : 2*(m/2) = m := Nat.mul_div_cancel' he.two_dvd
  have hc : (M₀:ℝ) ≤ (m:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show M₀*2 ≤ m by omega)
  have hd : (h₀:ℝ) ≤ h := by exact_mod_cast hh
  have e0 := corner_fine c0 (by norm_num) (by norm_num) hc hd hM' hh'
  have e1 := corner_fine c1 (by norm_num) (by norm_num) hc hd hM' hh'
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_div] at e0 e1
  intro q
  exact interval_win (by omega) (by omega) he hr e0 e1

end
end Halfspace.Two.Form
