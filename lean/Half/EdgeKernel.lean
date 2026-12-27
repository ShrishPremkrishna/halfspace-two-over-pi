import Half.MarkedEnergy

/-! # A weighted matching with a linear term on every edge

The diagonal and off-diagonal expectations are bilinear in the two
weights. The off-diagonal formula is only used when four distinct
positions exist. -/
namespace Halfspace.Two.Edge
open Finset Y.Matching
noncomputable section
variable {n : ℕ} {i j k l : Fin n} {a : Fin n → ℝ}

def cube (a : Fin n → ℝ) := ∑ i, a i^3
def quart (a : Fin n → ℝ) := ∑ i, a i^4

lemma pos (hn : 2 ≤ n) : 0 < pairs n := by
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [pairs]; exact mul_pos (by linarith) (by linarith)

def diag (a : Fin n → ℝ) (y z r s : ℝ) :=
  y*r*((dot a a)^2-quart a)/pairs n +
    z*s*(2*(n-2:ℝ)*dot a a)/pairs n - (y*s+z*r)*(2*cube a)/pairs n

def off (a : Fin n → ℝ) (y z r s : ℝ) :=
  y*r*(3*((dot a a)^2-2*quart a))/Marked.four n -
    z*s*(4*dot a a)/pairs n + (y*s+z*r)*(4*cube a)/(pairs n*(n-2:ℝ))

lemma same (ha : ∑ i, a i = 0) (hij : i ≠ j) (y z r s : ℝ) :
    avg (fun σ => onPair a i j 0 y z σ * onPair a i j 0 r s σ) = diag a y z r s := by
  have hn : 2 ≤ n := by
    have h := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial (Fin n) from ⟨⟨i,j,hij⟩⟩)
    rw [Fintype.card_fin] at h
    exact h
  apply mul_left_cancel₀ (pos hn).ne'
  rw [pair_cross ha hij,diag,cube,quart]
  unfold pairCross
  have := pos hn
  field_simp
  ring

lemma third (ha : ∑ i, a i = 0) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hn : 0 < (n:ℝ)-2) (y z : ℝ) :
    avg (fun σ => onPair a i j 0 y z σ * a (σ k)) =
      (2*y*cube a-2*z*((n:ℝ)-2)*dot a a)/(pairs n*(n-2:ℝ)) := by
  have hf : Sees {i,j} (onPair a i j 0 y z) := by
    intro σ τ h
    simp only [onPair,h i (by simp),h j (by simp)]
  have hd := draw_one _ _ hf (j := k) (by simp [hki,hkj]) a
  simp only [card_insert_of_notMem (show i ∉ ({j} : Finset _) by simp [hij]),
    card_singleton,sum_insert (show i ∉ ({j} : Finset _) by simp [hij]),sum_singleton,ha] at hd
  norm_num only [Nat.cast_add,Nat.cast_one,zero_sub,show (1:ℝ)+1=2 by norm_num] at hd
  have hh : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n by linarith)
  have he (σ : Perm n) : -(a (σ i) + a (σ j)) = onPair a i j 0 0 (-1) σ := by
    unfold onPair quad; ring
  rw [eq_div_iff (mul_pos (pos hh) hn).ne',mul_comm,mul_assoc,hd]
  simp only [he]
  rw [pair_cross ha hij,cube,pairCross]
  ring

lemma separate (ha : ∑ i, a i = 0) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hkl : k ≠ l)
    (y z r s : ℝ) :
    avg (fun σ => onPair a i j 0 y z σ * onPair a k l 0 r s σ) = off a y z r s := by
  have hn : 4 ≤ n := by
    have hc := card_le_univ ({k,l,i,j} : Finset (Fin n))
    simpa [hij,hki,hkj,hli,hlj,hkl] using hc
  have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < (n:ℝ)-2 := by linarith
  have h3 : 0 < (n:ℝ)-3 := by linarith
  have hp := pos (show 2 ≤ n by omega)
  have he (σ : Perm n) :
      onPair a i j 0 y z σ * onPair a k l 0 r s σ =
      (-r/2) * (onPair a i j 0 y z σ * onPair a k l 0 (-2) 0 σ) +
      s * (onPair a i j 0 y z σ * a (σ k) + onPair a i j 0 y z σ * a (σ l)) := by
    unfold onPair quad; ring
  have hd := pair_disjoint ha hij hki hkj hli hlj hkl 0 y z
  rw [mul_comm,← eq_div_iff (mul_pos (mul_pos hp h2) h3).ne'] at hd
  simp only [he,avg_add,avg_mul,hd,third ha hij hki hkj h2,third ha hij hli hlj h2]
  unfold off Marked.four disjointCross pairCross pairMean cube quart
  field_simp
  ring

end
end Halfspace.Two.Edge
