import Half.Switch
import Half.FlatTools

/-! # Testing a flat block on the balanced slice -/
namespace Halfspace.Y

open Real Finset Two
noncomputable section
variable {n q : ℕ} {a c : Fin n → ℝ} {b d : Fin q → ℝ} {μ δ : ℝ}

def full (a : Fin n → ℝ) (b : Fin q → ℝ) (x : Cube n) (y : Cube q) :=
  lin a x + lin b y

def level (x : Cube n) := lin (fun _ => 1) x

def Admissible (a : Fin n → ℝ) (b : Fin q → ℝ) (c : Fin n → ℝ) (d : Fin q → ℝ) : Prop :=
  ∃ β σ : ℝ, 0 < β ∧ β ≤ σ ∧ ∀ x y, level x ≠ 0 →
    0.714 * |β * full c d x y - σ * full a b x y| ≤ (σ - β) * |level x|

structure Deficit (a : Fin n → ℝ) (b : Fin q → ℝ) (μ : ℝ) : Prop where
  center : ∑ i, a i = 0
  unit : dot a a + dot b b = 1
  free : ∀ x y, form a b x y ≠ 0
  low : ∀ c d, (∑ i, c i = 0) → dot c c + dot d d = 1 → Admissible a b c d →
    E (fun x y => Real.sign (form a b x y) * form c d x y) < μ

lemma Deficit.mean (h : Deficit a b μ) : E (fun x y => |form a b x y|) < μ := by
  simpa only [sign_mul_self'] using h.low a b h.center h.unit
    ⟨1, 1, one_pos, le_rfl, fun _ _ _ => by simp⟩

lemma Deficit.neg (h : Deficit a b μ) : Deficit ((-1:ℝ) • a) ((-1:ℝ) • b) μ := by
  refine ⟨by simp [h.center], ?_, fun x y => ?_, ?_⟩
  · rw [dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right]
    linarith [h.unit]
  · rw [form_scale]
    exact mul_ne_zero (by norm_num) (h.free x y)
  rintro c d hc hu ⟨β,σ,hβ,hσ,hs⟩
  have h' := h.low ((-1:ℝ) • c) ((-1:ℝ) • d) (by simp [hc]) (by
    rw [dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right]
    linarith) (by
      refine ⟨β,σ,hβ,hσ,fun x y hx => ?_⟩
      have he := hs x y hx
      simp only [full, lin_smul] at he ⊢
      rw [show β * (-1 * lin c x + -1 * lin d y) - σ * (lin a x + lin b y) =
          -(β * (lin c x + lin d y) - σ * (-1 * lin a x + -1 * lin b y)) by ring, abs_neg]
      exact he)
  simpa only [form_scale, neg_one_mul, Real.sign_neg, neg_mul, mul_neg, one_mul] using h'

lemma level_gap (he : Even n) (x : Cube n) (hx : level x ≠ 0) : 2 ≤ |level x| := by
  obtain ⟨m, hm⟩ := he.two_dvd
  rw [level, lin_one] at hx ⊢
  have h : #{i | x i = true} ≠ m := by
    intro e
    rw [e, show (n:ℝ) = 2 * (m:ℝ) by exact_mod_cast hm] at hx
    exact hx (sub_self _)
  rw [le_abs]
  rcases lt_or_gt_of_ne h with h | h
  · right
    have h' : 2 * (#{i | x i = true} : ℝ) + 2 ≤ n := by exact_mod_cast (show 2 * #{i | x i = true} + 2 ≤ n by omega)
    linarith
  · left
    have h' : (n:ℝ) + 2 ≤ 2 * (#{i | x i = true} : ℝ) := by exact_mod_cast (show n + 2 ≤ 2 * #{i | x i = true} by omega)
    linarith

lemma append_parts (v : Fin (n+q) → ℝ) :
    Fin.append (G.front n v) (G.back n v) = v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

lemma safe_append (h : Admissible a b c d) :
    Safe 0.714 (G.flat n q) (Fin.append a b) (Fin.append c d) := by
  obtain ⟨β,σ,hβ,hσ,hs⟩ := h
  refine ⟨β,σ,hβ,hσ,fun z => ?_⟩
  obtain ⟨⟨x,y⟩,rfl⟩ := (join (finSumFinEquiv : Fin n ⊕ Fin q ≃ _)).surjective z
  rw [G.lin_flat, G.lin_split, G.front_append, G.back_append, G.lin_split, G.front_append, G.back_append]
  exact hs x y

lemma support_flat (hn : 0 < n) (he : Even n) (hc : ∑ i, c i = 0) :
    support (G.flat n q) (Fin.append a b) (Fin.append c d) =
      pn n * E (fun x y => Real.sign (form a b x y) * form c d x y) := by
  rw [support, G.flat_linear hn he, G.dot_flat, G.front_append, hc, mul_zero, zero_add,
    Ex_join (finSumFinEquiv : Fin n ⊕ Fin q ≃ _), E]
  simp only [form]
  rw [← on_slice he (fun x => Ex fun y =>
    Real.sign (lin a x + lin b y) * (lin c x + lin d y))]
  refine Ex_congr fun x => ?_
  simp only [G.lin_flat, G.lin_split (Fin.append a b), G.lin_split (Fin.append c d), G.front_append, G.back_append]
  split_ifs <;> simp

lemma deficit_of_failure (hn : 0 < n) (he : Even n) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1) (hδ : 0 < δ) (hδ' : δ ≤ 0.714)
    (hμ : 0.714 ≤ μ) (target : 2/π < pn n^2 * (n + μ^2))
    (hf : Strict (G.flat n q + δ • Fin.append a b))
    (hw : W (G.flat n q + δ • Fin.append a b) ≤ 2/π) : Deficit a b μ := by
  refine ⟨ha, hv, fun x y => ?_, fun c d hc hu hs => ?_⟩
  · have h := hf (join finSumFinEquiv (x.val, y))
    rw [lin_add, lin_smul, G.lin_flat, G.lin_split, G.front_append, G.back_append,
      (block_zero he x.val).mpr x.property, zero_add] at h
    exact right_ne_zero_of_mul h
  · have ho : dot (G.flat n q) (Fin.append c d) = 0 := by rw [G.dot_flat, G.front_append, hc]
    have ht := switch_test hδ hδ' hμ hf (safe_append hs) ho
      (by rw [G.dot_split, G.front_append, G.back_append, hu])
    rw [F, G.flat_moment hn he, G.flat_norm, support_flat hn he hc] at ht
    by_contra! h
    have hp := pn_pos n
    have hh : ((n:ℝ)+μ^2)*pn n ≤ √(((n:ℝ)+μ^2)*W (G.flat n q + δ • Fin.append a b)) := by
      apply le_trans _ ht
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ μ * pn n by
        have : 0 ≤ μ := by linarith
        positivity)]
    have hd : 0 < (n:ℝ) + μ^2 := by positivity
    have h0 : 0 ≤ W (G.flat n q + δ • Fin.append a b) := sum_nonneg fun _ _ => sq_nonneg _
    have h2 := pow_le_pow_left₀ (by positivity) hh 2
    rw [sq_sqrt (mul_nonneg hd.le h0)] at h2
    linarith only [h2, mul_lt_mul_of_pos_left (hw.trans_lt target) hd]

end
end Halfspace.Y
