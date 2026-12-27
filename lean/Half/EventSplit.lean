import Half.EventGroup

namespace Halfspace.Two.Event
open Real Finset G
noncomputable section
variable {i j k q : ℕ}

structure Split (H S v : Vec i j k q) where
  N : Noise i j k q
  a : ℝ
  d : ℝ
  e : ℝ
  b : ℝ
  c : ℝ
  pos : 0 < b
  budget : dot (grp i j k q a d e) (grp i j k q a d e) + b^2 ≤ 0.7^2
  omitted : dot (grp i j k q a d e) S = 0
  form : v = grp i j k q a d e + b • (N.vec + c • S)
  norm : N.size + c^2 * dot S S = 1
  perp : dot H (N.vec + c • S) = 0

lemma split {u v w : ℝ} {V : Vec i j k q} (ho : dot (grp i j k q 1 2 3) (grp i j k q u v w) = 0)
    (hw : dot V V ≤ 0.7^2)
    (hn : ∀ a d e, dot (grp i j k q a d e) (grp i j k q u v w) = 0 →
      V ≠ grp i j k q a d e) :
    Nonempty (Split (grp i j k q 1 2 3) (grp i j k q u v w) V) := by
  let S := grp i j k q u v w
  obtain ⟨f,g,h,hproj⟩ := projection V
  let M := grp i j k q f g h
  let r := dot M S / dot S S
  let E := M - r • S
  have hE : dot E S = 0 := by
    rw [show E = M-r • S from rfl,dot_sub_left,dot_smul_left]
    by_cases hz : dot S S = 0
    · rw [(dot_self_eq_zero S).mp hz]; simp
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hz).symm
  have hg : E = grp i j k q (f-r*u) (g-r*v) (h-r*w) := grp_sub _ _ _ _ _ _ _
  have hv : V-E ≠ 0 := by
    rw [hg,sub_ne_zero]
    exact hn _ _ _ (hg ▸ hE)
  let b := √(dot (V-E) (V-E))
  have hb : 0 < b := hat_pos hv
  let T := hat (V-E)
  let c := b⁻¹*r
  have ht : dot T T = 1 := hat_self hv
  have hT : b • T = V-E := by
    unfold T hat
    rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
  have hres : T-c • S = b⁻¹ • (V-M) := by
    change b⁻¹ • (V-(M-r • S)) - (b⁻¹*r) • S = _
    rw [← smul_smul,← smul_sub]
    congr 1
    abel
  obtain ⟨N,hN⟩ := exists_noise (T-c • S) (by
    intro a d e
    rw [hres,dot_smul_right,hproj a d e,mul_zero])
  have hNV : N.vec+c • S = T := by rw [hN,sub_add_cancel]
  have hET : dot E T = 0 := by
    rw [← hNV,dot_add_right,dot_smul_right,hE,hg,N.perp]; ring
  have hf : V = E+b • (N.vec+c • S) := by rw [hNV,hT,add_sub_cancel]
  refine ⟨⟨N, f-r*u, g-r*v, h-r*w, b, c, hb, ?_, by rw [← hg]; exact hE, by rw [← hg]; exact hf, ?_, ?_⟩⟩
  · rw [← hg]
    rw [hf,hNV,dot_add_self,dot_smul_right,dot_smul_left,dot_smul_right,ht,hET] at hw
    linarith only [hw]
  · rw [← hNV,dot_add_self,dot_smul_right,dot_comm N.vec S,N.perp,
      dot_smul_left,dot_smul_right,N.norm] at ht
    change N.size+c^2*dot S S = 1
    linarith only [ht]
  · rw [dot_add_right,N.perp,dot_smul_right,ho]; ring

end
end Halfspace.Two.Event
