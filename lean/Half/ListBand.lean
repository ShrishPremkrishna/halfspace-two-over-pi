import Half.TestLightInt

/-! # A covariance band from integer row sums

Subtract a symmetric rank-two term that vanishes on perpendicular
directions. The shift cancels every off-diagonal entry incident to a
unit weight. Gershgorin's estimate on the remaining matrix keeps the
bound independent of the number of free signs. -/
namespace Halfspace.Two.Test
open Real Finset
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {p : LightPlan} {a : Scalar}

private lemma quadratic_lower (v : Fin n → ℝ) (A : Mat n) (hs : ∀ i j, A i j = A j i)
    {d : ℝ} (h : ∀ i, d ≤ A i i - ∑ j, if i = j then 0 else |A i j|) :
    d * dot v v ≤ eval₂ v A := by
  let f := fun i j => if i = j then A i i else -|A i j|
  have hrow (i) : d ≤ ∑ j, f i j := by
    have he (j) : f i j = (if i = j then A i i else 0) -
        (if i = j then 0 else |A i j|) := by unfold f; split <;> simp
    simpa only [he,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true] using h i
  have h₁ : d * dot v v ≤ ∑ i, ∑ j, f i j * v i ^ 2 := by
    rw [dot_self_eq,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have h₂ : d * dot v v ≤ ∑ i, ∑ j, f i j * v j ^ 2 := by
    rw [sum_comm]
    have he (i j) : f i j = f j i := by unfold f; by_cases hh : i = j <;> simp [*,Ne.symm]
    simpa only [show ∀ i j, f i j = f j i from he] using h₁
  have h₃ : (∑ i, ∑ j, f i j * v i ^ 2) + (∑ i, ∑ j, f i j * v j ^ 2) ≤
      2 * eval₂ v A := by
    simp only [← sum_add_distrib,eval₂,mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    unfold f
    split
    · subst j; exact le_of_eq (by ring)
    rcases le_total 0 (A i j) with ha|ha
    · rw [abs_of_nonneg ha]
      linarith only [mul_nonneg ha (sq_nonneg (v i + v j))]
    · rw [abs_of_nonpos ha]
      linarith only [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (v i-v j))]
  linarith only [h₁,h₂,h₃]

def bandShift (g : Groups) (i : ℕ) : ℤ :=
  i * numerator g [1,1] - 2 * numerator g [1,i]

def bandDiag (g : Groups) (i : ℕ) : ℤ :=
  2 * ((count g : ℤ) + i * bandShift g i)

def bandEdge (g : Groups) (i j : ℕ) : ℤ :=
  |2 * numerator g [i,j] + i * bandShift g j + j * bandShift g i|

def bandWidth (g : Groups) (i : ℕ) : ℤ := rest g [i] (bandEdge g i)

noncomputable def bandMatrix (w : Fin n → ℕ) (g : Groups) : Mat n := fun i j =>
  2 * (count g:ℝ) * cov (block w) i j +
    vec (block w) i * bandShift g (w j) + vec (block w) j * bandShift g (w i)

private lemma band_sym (w : Fin n → ℕ) (g : Groups) (i j : Fin n) :
    bandMatrix w g i j = bandMatrix w g j i := by
  unfold bandMatrix
  rw [cov_swap]; ring

private lemma band_eval (v : Fin n → ℝ) (ho : dot (vec (block w)) v = 0) :
    eval₂ v (bandMatrix w g) = 2 * (count g:ℝ) * moment (block w) v 2 := by
  let u := fun i => (bandShift g (w i) : ℝ)
  have he : eval₂ v (bandMatrix w g) = 2 * (count g:ℝ) * eval₂ v (cov (block w)) +
      dot (vec (block w)) v * dot u v + dot u v * dot (vec (block w)) v := by
    simp only [eval₂,bandMatrix,dot,u,sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [he,ho,zero_mul,mul_zero,add_zero,add_zero,eval_cov]

private lemma band_entries (hw : Matches w g) (he : total g = 2 * center g)
    (hz : 0 < count g) (hp : 0 < prob (block w)) (i : Fin n) :
    bandMatrix w g i i = (bandDiag g (w i) : ℝ) ∧
    (∑ j, if i = j then 0 else |bandMatrix w g i j|) = (bandWidth g (w i) : ℝ) := by
  constructor
  · simp only [bandMatrix,cov_self hp,bandDiag,vec,block]
    push_cast
    ring
  have hh (j : Fin n) (hij : i ≠ j) :
      |bandMatrix w g i j| = (bandEdge g (w i) (w j) : ℝ) := by
    have hc : cov (block w) i j = (numerator g [w i,w j] : ℝ) / count g := by
      simpa [show charList [i,j] = fun x => sg (x i) * sg (x j) by
        funext x; simp [charList], cov] using hw.moment_eq he (l := [i,j]) (by simp [hij])
    simp only [bandMatrix,hc,bandEdge,vec,block]
    push_cast
    congr 1
    field_simp
  have hsum := axis hw [i] (by simp) (fun j => if i = j then 0 else bandEdge g (w i) (w j))
    (bandEdge g (w i)) (by simp [bandEdge,bandShift,numerator])
    (fun j hj => ite_eq_right (Ne.symm (by simpa using hj)))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_true,zero_add] at hsum
  rw [bandWidth,← hsum,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  split
  · simp
  · exact hh j ‹_›

private lemma quadratic_band (v : Fin n → ℝ) (A : Mat n) (hs : ∀ i j, A i j = A j i)
    {d e r : ℝ} (hr : 0 < r)
    (h : ∀ i, d ≤ r * (A i i - ∑ j, if i = j then 0 else |A i j|) ∧
      r * (A i i + ∑ j, if i = j then 0 else |A i j|) ≤ e) :
    d * dot v v ≤ r * eval₂ v A ∧ r * eval₂ v A ≤ e * dot v v := by
  constructor
  · rw [← div_le_iff₀' hr, mul_div_right_comm]
    exact quadratic_lower v A hs fun i => (div_le_iff₀' hr).mpr (h i).1
  · have hu := quadratic_lower v (fun i j => -A i j) (fun i j => by rw [hs])
      (d := -(e/r)) (by
        intro i
        simp only [abs_neg]
        linarith only [(le_div_iff₀' hr).mpr (h i).2])
    rw [← le_div_iff₀' hr, mul_div_right_comm]
    simp only [eval₂, neg_mul, sum_neg_distrib, neg_le_neg_iff] at hu
    exact hu

def finiteBand (g : Groups) (p : LightPlan) (a : Scalar) : Bool :=
  decide (0 ≤ p.z ∧
    314159265359 * energy g * ((count g:ℤ) * p.t)^2 ≤
      2 * 10^11 * ((p.z+1)*2^size g)^2) &&
  (types g).all fun i =>
    let d := bandDiag g i
    let e := bandWidth g i
    decide (0 ≤ d-e ∧ 0 ≤ d+e ∧ 2*(count g:ℤ)*(p.t-a.delta) ≤ p.z*(d-e) ∧
      (p.z+1)*(d+e) ≤ 2*(count g:ℤ)*(p.t+a.eta))

private lemma upper_z {d z t b c : ℝ} (hd : 0 < d) (hz : 0 ≤ z) (ht : 0 < t) (hb : 0 < b)
    (hc : 314159265359*d*(c*t)^2 ≤ 2*10^11*((z+1)*b)^2) :
    √(π*d/2)*(c/b) ≤ (z+1)/t := by
  have hπ : 10^11 * π ≤ (314159265359:ℝ) := by linarith [pi_lt_d20]
  have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ hd.le)
    (sq_nonneg (c*t))).trans hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  field_simp
  linarith only [hh]

theorem finite_band (hw : Matches w g) (hc : lightGuard g p = true)
    (hb : finiteBand g p a = true) :
    Band (block w) (a.delta/(p.t:ℝ)) (a.eta/(p.t:ℝ)) := by
  have hl := light_valid hw hc
  obtain ⟨he,hd,hc',ht,_⟩ := of_decide_eq_true hc
  have hd' : 0 < (energy g:ℝ) := by exact_mod_cast hd
  have ht' : 0 < (p.t:ℝ) := by exact_mod_cast ht
  obtain ⟨h₀,hall⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hz,hup⟩ := of_decide_eq_true h₀
  let m := normFactor (block w) * prob (block w)
  have hm : 0 < m := mul_pos (norm_pos hl.pos) hl.nonzero
  have hu : m ≤ ((p.z:ℝ)+1)/p.t := by
    unfold m normFactor
    rw [hw.energy_eq, hw.prob_eq he]
    exact upper_z hd' (by exact_mod_cast hz) ht' (by positivity) (by exact_mod_cast hup)
  let r := m / (2*(count g:ℝ))
  have hr : 0 < r := by unfold r; positivity
  intro v ho
  have heq : tied (block w) (fun x => lin v x ^ 2) = r * eval₂ v (bandMatrix w g) := by
    rw [band_eval v ho,tied,moment,cond]
    unfold r m
    have hp := hl.nonzero
    field_simp
  rw [heq]
  apply quadratic_band v _ (band_sym w g) hr
  intro i
  obtain ⟨hdg,hwd⟩ := band_entries hw he hc' hl.nonzero i
  rw [hdg,hwd]
  obtain ⟨hn,hp,hlo,hhi⟩ := of_decide_eq_true (List.all_eq_true.mp hall _ (hw.type_mem i))
  let D := (bandDiag g (w i):ℝ)
  let E := (bandWidth g (w i):ℝ)
  have h₁ : 2*(count g:ℝ)*(p.t-a.delta) ≤ p.z*(D-E) := by unfold D E; exact_mod_cast hlo
  have h₂ : ((p.z:ℝ)+1)*(D+E) ≤ 2*(count g:ℝ)*(p.t+a.eta) := by unfold D E; exact_mod_cast hhi
  have hn' : 0 ≤ D-E := by unfold D E; exact_mod_cast hn
  have hp' : 0 ≤ D+E := by unfold D E; exact_mod_cast hp
  change 1 - _ ≤ r * (D-E) ∧ r * (D+E) ≤ 1 + _
  unfold r
  constructor
  · have hy : (p.z:ℝ)/p.t ≤ m := hl.mass_lower
    have hh := mul_le_mul_of_nonneg_right hy hn'
    field_simp at hh ⊢
    linarith only [hh,h₁]
  · have hh := mul_le_mul_of_nonneg_right hu hp'
    field_simp at hh ⊢
    linarith only [hh,h₂]

end Halfspace.Two.Test
