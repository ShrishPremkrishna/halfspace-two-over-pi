import Half.YcRetain
import Half.YcSound

/-! # Sorting and orienting the slice for the three certificates -/

namespace Halfspace.Y
open Real Finset FlatCert

variable {n q M A H R : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ} {e L w r : ℝ}

lemma orient (a : Fin n → ℝ) (hn : 2 ≤ n) :
    ∃ (p : Equiv.Perm (Fin n)) (s : ℝ), (s = 1 ∨ s = -1) ∧
      Antitone (fun i => s * a (p i)) ∧
      0 ≤ s * a (p ⟨0,by omega⟩) + s * a (p ⟨n-1,by omega⟩) := by
  let p := Tuple.sortDesc a
  have hp : Antitone (fun i => a (p i)) := Tuple.antitone_sortDesc a
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨n-1,by omega⟩
  rcases le_or_gt 0 (a (p i) + a (p j)) with h|h
  · exact ⟨p,1,Or.inl rfl,by simpa using hp,by simpa using h⟩
  refine ⟨Fin.revPerm.trans p,-1,Or.inr rfl,?_,?_⟩
  · intro u v huv
    simp only [neg_one_mul,neg_le_neg_iff]
    exact hp (Fin.rev_anti huv)
  have h₁ : i.rev = j := by ext; simp [i,j,Fin.rev]
  have h₂ : j.rev = i := by rw [← h₁,Fin.rev_rev]
  change 0 ≤ -1*a (p i.rev) + -1*a (p j.rev)
  rw [h₁,h₂]; linarith

lemma clipped_perm (p : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (s w r : ℝ) :
    clipped (fun i => s * a (p i)) w r = clipped (s • a) w r := by
  unfold clipped
  rw [← sm_equiv (permSlice p) (fun x => max |lin (fun i => s*a (p i)) x.val + w| (0.7071*r))]
  have h (x : Slice n) : lin (fun i => s*a (p i)) (permSlice p x).val = lin (s • a) x.val :=
    Equiv.sum_comp p (fun i => s * a i * sg (x.val i))
  simp only [h]

lemma clipped_orient (he : Even n) (p : Equiv.Perm (Fin n)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (a : Fin n → ℝ) (w r : ℝ) :
    clipped (fun i => s * a (p i)) w r = clipped a w r := by
  rw [clipped_perm]
  rcases hs with rfl|rfl
  · simp
  rw [← clipped_neg he a]
  simp only [clipped, lin_smul, neg_one_mul, show ∀ t : ℝ, -t+w = -(t + -w) by
    intro t; ring, abs_neg]

lemma SmallCase.certified (c : SmallCase n M A H R e L) :
    Nonempty (Certificate n M A H R) := by
  cases c
  · exact ⟨cert6⟩
  · exact ⟨cert8⟩
  · exact ⟨cert10⟩

lemma SmallCase.impossible (c : SmallCase n M A H R e L) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1) (hw : Deficit a b (M/100000)) : False := by
  have hp := c.same_bound hw
  obtain ⟨hn,he⟩ := c.size
  have h₂ : 2 ≤ n := by omega
  obtain ⟨w,r,hu⟩ := c.retain ha hv hw
  obtain ⟨p,s,hs,hsort,hor⟩ := orient a h₂
  let v (i : Fin n) := s * a (p i)
  have hv' : dot v v = dot a a := by
    rw [dot_self_eq, dot_self_eq]
    simp only [v, mul_pow, show s^2 = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    exact Equiv.sum_comp p (fun i => a i ^ 2)
  have hab : |s| = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hp' (i j : Fin n) (hij : i ≠ j) : |v i + v j| < A/1000 := by
    rw [show v i + v j = s*(a (p i)+a (p j)) by unfold v; ring, abs_mul, hab, one_mul]
    exact hp _ _ (p.injective.ne hij)
  have hb : Bounds M A H R v w r h₂ := by
    refine ⟨hsort,?_,hor,hu.w0,hu.r0,hu.rest,?_,?_,?_,hu.single,?_⟩
    · unfold v; rw [← mul_sum, Equiv.sum_comp p a, ha, mul_zero]
    · exact (le_abs_self _).trans (hp' _ _ (by intro h; have := congrArg Fin.val h; simp at this)).le
    · have hh := (abs_lt.mp (hp' ⟨n-1,by omega⟩ ⟨n-2,by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega))).1
      linarith
    · refine le_trans (add_le_add (le_abs_self _) (le_refl w)) ?_
      rw [show |v ⟨0,by omega⟩| = |a (p ⟨0,by omega⟩)| by unfold v; rw [abs_mul,hab,one_mul]]
      exact hu.mixed _
    have hm := hu.mean.trans hw.mean.le
    rw [← clipped_orient he p hs, clipped, sm, E] at hm
    simp only [Ex_const] at hm
    rw [div_le_iff₀ (slice_pos n), slice_card, mul_comm ((M:ℝ)/100000)] at hm
    exact hm
  obtain ⟨cert⟩ := c.certified
  have h := sound cert hb
  rw [hv'] at h
  linarith only [h, hu.square, hv]

end Halfspace.Y
