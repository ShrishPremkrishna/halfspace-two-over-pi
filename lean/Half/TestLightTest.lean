import Half.TestDirection
import Half.TestLightGuard

/-! # Two shifted cosines and the pair test

Separate the five scalar inequalities from the integral estimates. The
inverse shift only needs to hold for normals with the coordinate cap
and with no large signed pair. The two tilt inequalities are evaluated
at the endpoints, even when the off-tie switch bound is sharp.
-/
namespace Halfspace.Two.Test
open Real
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {v : Fin n → ℝ}
variable {p y δ η J K L z : ℝ}

def Minorant := ∀ x : ℝ, 1-cos (1.25*x) + 0.135*(1-cos (3.6*x)) ≤ 0.9412*|x|

def shifted (k : Fin n → ℤ) (v : Fin n → ℝ) (s : ℝ) :=
  tied k fun x => cos (s * lin v x)

def Narrow (v : Fin n → ℝ) := ∀ b, IsPair b → dot v b ≤ 1.115

lemma Low.inverse (h : Low k v y) (hm : Minorant) (hp : p ≤ normFactor k * prob k)
    (hj : shifted k v 1.25 ≤ J) (hk : shifted k v 3.6 ≤ K)
    (hy : 0.9412*y ≤ 1.135*p-J-0.135*K) : False := by
  have he := tied_mono (k := k) fun x _ => hm (lin v x)
  rw [tied_add, tied_sub, tied_mul, tied_sub, tied_mul] at he
  change normFactor k * prob k - shifted k v 1.25 +
    0.135 * (normFactor k * prob k - shifted k v 3.6) ≤
      0.9412 * tied k (fun x => |lin v x|) at he
  linarith only [he,h.self,hp,hj,hk,hy]

def leftEnd : ℝ := 1.115 / √2
def rightEnd : ℝ := 0.9
def sine (r : ℝ) := √(1-r^2)

lemma left_pos : 0 < leftEnd := by unfold leftEnd; positivity

lemma ends : leftEnd ≤ rightEnd := by
  unfold leftEnd rightEnd
  rw [div_le_iff₀ (by positivity : 0 < √2)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by norm_num)]
  norm_num

lemma sine_circle {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : r^2+sine r^2 = 1 := by
  rw [sine, sq_sqrt (by nlinarith), add_sub_cancel]

structure Comparisons (p y δ η J K L z : ℝ) : Prop where
  delta : 0 ≤ δ
  cancel : 0 ≤ z
  length : 0 < L
  inverse : 0.9412*y ≤ 1.135*p-J-0.135*K
  left_pos : 0 ≤ tiltCoeff δ η leftEnd
  right_pos : 0 ≤ tiltCoeff δ η rightEnd
  left : y ≤ L/2 * tiltCoeff δ η leftEnd + sine leftEnd * z
  right : y ≤ L/2 * tiltCoeff δ η rightEnd + sine rightEnd * z

structure Estimates (k : Fin n → ℤ) (y δ η J K L z : ℝ) : Prop where
  band : Band k δ η
  ordinary : ∀ v, dot (vec k) v = 0 → dot v v = 1 → shifted k v 1.25 ≤ J
  inverse : ∀ v, dot (vec k) v = 0 → dot v v = 1 → Narrow v →
    (∀ i, |v i| < y + max δ η) → shifted k v 3.6 ≤ K
  length_lower : ∀ b, IsPair b → L ≤ length k b
  safe : ∀ b, IsPair b → 0.70 * (1 + |dot (vec k) b| / mass k) ≤ leftEnd * length k b
  exists_tie : ∀ b, IsPair b → ∃ x, lin (vec k) x = 0 ∧ lin b x = 0
  cancel : ∀ b, IsPair b → ∀ u, dot (vec k) u = 0 → dot u u = 1 →
    dot (direction k b) u = 0 → z ≤ cancellation k (direction k b) u

theorem light_test (hm : Minorant) (h : LightBounds k p y)
    (hg : ∀ x, lin (vec k) x ≠ 0 → 2 ≤ |lin (vec k) x|)
    (hc : Comparisons p y δ η J K L z) (he : Estimates k y δ η J K L z) :
    Stable k 0.70 := by
  by_contra hf
  obtain ⟨v,hl⟩ := low_of_failure h hf
  by_cases hn : Narrow v
  · exact hl.inverse hm h.mass_lower (he.ordinary v hl.perp hl.unit)
      (he.inverse v hl.perp hl.unit hn (hl.max_coord h.pos he.band hc.delta)) hc.inverse
  unfold Narrow at hn
  push Not at hn
  obtain ⟨b,hb,hv⟩ := hn
  have hp := hc.length.trans_le (he.length_lower b hb)
  obtain ⟨u,β,ht⟩ := hl.decompose h.pos hb hp (he.exists_tie b hb)
  have hr : leftEnd ≤ dot v (direction k b) := by
    rw [direction, dot_comm, hat_dot, dot_comm (project k b) v, project_dot hl.perp]
    change _ ≤ (length k b)⁻¹ * dot v b
    rw [← div_eq_inv_mul]
    unfold leftEnd
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.115) hp (length_bound h.pos hb)).trans
      (div_le_div_of_nonneg_right hv.le hp.le)
  have hR : rightEnd ≤ 1 := by norm_num [rightEnd]
  exact ht.exclude hl he.band (he.cancel b hb u ht.u_perp ht.u_unit ht.orth) hc.cancel
    left_pos.le (sine_circle left_pos.le (ends.trans hR))
    (sine_circle (left_pos.le.trans ends) hR) (sqrt_nonneg _) hr ends (he.length_lower b hb)
    (direction_limited h.pos hp hb hg (he.safe b hb)) hc.left_pos hc.right_pos hc.left hc.right

end
end Halfspace.Two.Test
