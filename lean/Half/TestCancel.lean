import Half.TestMerge
import Half.TestMinorant

/-! # Cancellation lower bound from a single cosine on the merged block -/
namespace Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {b u : Fin n → ℝ}

lemma direction_orth (hn : 0 < length k b) (ho : dot (vec k) u = 0)
    (hu : dot (direction k b) u = 0) : dot b u = 0 := by
  rw [direction,hat_dot] at hu
  have hh := (mul_eq_zero.mp hu).resolve_left (inv_ne_zero hn.ne')
  rwa [project,dot_sub_left,dot_smul_left,ho,mul_zero,sub_zero] at hh

namespace PairData
variable (a : PairData b)

lemma projection (ho : dot (vec k) u = 0) (hu : dot u u = 1) (hb : dot b u = 0) :
    1 ≤ dot (project (a.merge k) (a.drop u)) (project (a.merge k) (a.drop u)) := by
  have h (v : Fin n → ℝ) : dot (a.drop v) u = dot v u := by
    rw [drop,dot_sub_left,dot_smul_left,hb,mul_zero,sub_zero]
  have he : dot (project (a.merge k) (a.drop u)) u = 1 := by
    rw [project,dot_sub_left,dot_smul_left,a.vec_merge,h,h,ho,hu,mul_zero,sub_zero]
  simpa only [he,hu,one_pow,mul_one] using dot_cs (project (a.merge k) (a.drop u)) u

lemma remainder (hd : 0 < mass (a.merge k)) (ho : dot (vec k) u = 0)
    (hu : dot u u = 1) (hb : dot b u = 0) :
    ∃ v, dot (vec (a.merge k)) v = 0 ∧ dot v v = 1 ∧
      tied (a.merge k) (fun x => |lin v x|) ≤
      tied (a.merge k) (fun x => |lin (a.drop u) x|) := by
  let w := project (a.merge k) (a.drop u)
  have hw : 1 ≤ dot w w := a.projection ho hu hb
  have hw' : w ≠ 0 := by intro h; norm_num [h] at hw
  refine ⟨hat w, ?_, hat_self hw', tied_mono ?_⟩
  · rw [hat,dot_smul_right,show dot (vec (a.merge k)) w = 0 from project_perp hd _,mul_zero]
  intro x hx
  have he : lin w x = lin (a.drop u) x := project_lin hx _
  rw [hat,lin_smul,he,abs_mul,abs_inv,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_sqrt.mpr hw))

lemma cancellation_eq (hn : 0 < length k b) (u : Fin n → ℝ) :
    2 * normFactor (a.merge k) * cancellation k (direction k b) u =
      normFactor k * tied (a.merge k) (fun x => |lin (a.drop u) x|) := by
  have he : cancellation k (direction k b) u =
      normFactor k * ties k (fun x => |lin u x| * (if lin b x = 0 then 1 else 0)) := by
    unfold cancellation tied ties
    congr 1
    apply Ex_congr
    intro x
    split
    · simp [direction_lin ‹_›, hn.ne']
    · rfl
  rw [he, tied, ← a.expectation k u (fun x => |x|)]
  ring

end PairData

def CancelTest (k k' : Fin n → ℤ) (z : ℝ) : Prop :=
  0 < mass k' ∧ ∃ p J s r : ℝ, 0 < p ∧ 0 < s ∧ 0 ≤ r ∧
    mass k' ≤ r^2 * mass k ∧ 2*r*z*(0.725*s) ≤ p-J ∧
    p ≤ normFactor k' * prob k' ∧
    ∀ v, dot (vec k') v = 0 → dot v v = 1 → shifted k' v s ≤ J

variable {k' : Fin n → ℤ} {z : ℝ}

lemma CancelTest.pos (h : CancelTest k k' z) : 0 < prob k' := by
  obtain ⟨hd,_,_,_,_,hp,_,_,_,_,he,_⟩ := h
  exact pos_of_mul_pos_right (hp.trans_le he) (norm_pos hd).le

lemma single_shift {s J p : ℝ} (hs : 0 < s) (hp : p ≤ normFactor k * prob k)
    (hj : shifted k u s ≤ J) :
    p-J ≤ 0.725*s*tied k (fun x => |lin u x|) := by
  have he := tied_mono (k := k) (f := fun x => 1 - cos (s * lin u x))
    (g := fun x => 0.725*s*|lin u x|) fun x _ => by
      rw [mul_assoc, ← abs_of_pos hs, ← abs_mul]
      simpa only [abs_of_pos hs] using simple_minorant (s * lin u x)
  rw [tied_sub,tied_mul] at he
  exact (sub_le_sub hp hj).trans he

theorem CancelTest.bound (hd : 0 < mass k) (hz : 0 ≤ z) (a : PairData b)
    (h : CancelTest k (a.merge k) z) (hn : 0 < length k b)
    (ho : dot (vec k) u = 0) (hu : dot u u = 1) (he : dot (direction k b) u = 0) :
    z ≤ cancellation k (direction k b) u := by
  obtain ⟨hd',p,J,s,r,hp,hs,hr,hm,hc,hp',hj⟩ := h
  obtain ⟨v,hv,hv',hv''⟩ := a.remainder hd' ho hu (direction_orth hn ho he)
  have h₁ : 2*r*z ≤ tied (a.merge k) (fun x => |lin (a.drop u) x|) := by
    refine le_trans ?_ hv''
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 0.725*s)
    rw [mul_comm (tied _ _) (0.725*s)]
    exact hc.trans (single_shift hs hp' (hj v hv hv'))
  have h₂ : normFactor (a.merge k) ≤ r * normFactor k := by
    apply le_of_sq_le_sq _ (mul_nonneg hr (norm_pos hd).le)
    rw [mul_pow,norm_sq hd,norm_sq hd']
    linarith only [mul_le_mul_of_nonneg_left hm pi_pos.le]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) (norm_pos hd'))
  rw [a.cancellation_eq hn]
  linarith only [mul_le_mul_of_nonneg_right h₂ hz,mul_le_mul_of_nonneg_left h₁ (norm_pos hd).le]

end
end Halfspace.Two.Test
