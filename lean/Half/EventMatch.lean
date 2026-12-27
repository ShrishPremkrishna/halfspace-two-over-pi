import Half.Matching

/-! # Matching on independent slices

Keep the shift inside Szarek's bound when averaging the matchings.
This treats groups of size three by the same estimate as larger groups. -/
namespace Halfspace.Two.Event
open Real Finset G Y.Matching
noncomputable section
variable {n : ℕ}

private lemma avg_norm (f g : Perm n → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    √(avg f ^ 2 + avg g ^ 2 + a) ≤ avg (fun i => √(f i ^ 2 + g i ^ 2 + a)) := by
  let u := avg f
  let v := avg g
  let R := √(u^2+v^2+a)
  have hr : R^2 = u^2+v^2+a := sq_sqrt (by positivity)
  have hp : 0 ≤ R := sqrt_nonneg _
  have hh (i : Perm n) : u*f i+v*g i+a ≤ R * √(f i ^ 2+g i ^ 2+a) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hr,sq_sqrt (by positivity)]
    linarith only [sq_nonneg (u*g i-v*f i),mul_nonneg ha (sq_nonneg (u-f i)),
      mul_nonneg ha (sq_nonneg (v-g i))]
  have h := avg_mono hh
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_const,avg_mul] at h
  change R ≤ _
  rcases hp.eq_or_lt with hz|hz
  · rw [← hz,← avg_const (n := n) 0]
    exact avg_mono fun _ => sqrt_nonneg _
  apply le_of_mul_le_mul_left _ hz
  rw [← sq,hr]
  simpa only [sq,u,v] using h

def Rate (n : ℕ) (x r : ℝ) : Prop :=
  n ≤ 1 ∨ (|x| ≤ n ∧ 4*r*((n:ℝ)-1)^2 ≤ (n-|x|)^2)

private lemma match_sq {m : ℕ} {v : Fin n → ℝ} {x : Cube n} {c : Perm n → ℝ}
    {D : Perm n → Fin m → ℝ} {r : ℝ} (hm : Matching v x m c D)
    (hv : μ v = 0) (hr : Rate n (total x) r) :
    2*r*dot v v ≤ avg (fun i => √(dot (D i) (D i))) ^ 2 := by
  by_cases hn : n ≤ 1
  · have hz : v = 0 := by
      interval_cases n
      · funext i; exact Fin.elim0 i
      · simp [μ] at hv
        funext i; rw [Subsingleton.elim i 0]; exact hv
    rw [hz,dot_zero_left,mul_zero]
    exact sq_nonneg _
  obtain ⟨hx,hg⟩ := hr.resolve_left hn
  have hp : 1 < (n:ℝ) := by exact_mod_cast Nat.lt_of_not_le hn
  have he : lengthC v ^ 2 = dot v v := by
    rw [lengthC_sq,centered_norm (by omega),hv]; ring
  have h0 := lengthC_nonneg v
  have h1 : 0 < (n:ℝ)-1 := by linarith
  have h2 := sub_nonneg.mpr hx
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm.energy 2)
  rw [div_pow,mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),he,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hg (dot_self_nonneg v)]

def Strong (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ⦃q : ℕ⦄ (b : Fin q → ℝ) (z : ℝ),
    √(z^2 + dot b b + a) / √2 ≤ Ex fun w => f (z + lin b w)

lemma start {q : ℕ} (b : Fin q → ℝ) : Strong (shifted b) (dot b b) := by
  intro p d z
  have hs := shifted_lower (Fin.append d b) z
  rw [dot_split (k := p),front_append,back_append,← add_assoc,shifted,
    Y.Ex_join (finSumFinEquiv : Fin p ⊕ Fin q ≃ _)] at hs
  simpa only [lin_split,front_append,back_append,← add_assoc,shifted] using hs

def layer (v : Fin n → ℝ) (x : Cube n) (f : ℝ → ℝ) (z : ℝ) :=
  avg fun σ => f (z + lin v (shuffle σ x))

lemma Strong.step {f : ℝ → ℝ} {a r : ℝ} (hf : Strong f a) (ha : 0 ≤ a)
    {v : Fin n → ℝ} (hv : μ v = 0) {x : Cube n} (hr : Rate n (total x) r) :
    Strong (layer v x f) (a + 2*r*dot v v) := by
  intro q b z
  obtain ⟨m,c,D,hm⟩ := matching v x
  unfold layer
  rw [ex_avg, hm.law (fun u => Ex fun w => f (z + lin b w + u))]
  have hs (i : Perm n) :
      √((z+c i)^2 + (√(dot (D i) (D i)))^2 + (dot b b+a)) / √2 ≤
      Ex fun y => Ex fun w => f (z + lin b w + (c i + lin (D i) y)) := by
    have h := hf (Fin.append (D i) b) (z+c i)
    rw [dot_split (k := m),front_append,back_append,
      Y.Ex_join (finSumFinEquiv : Fin m ⊕ Fin q ≃ _)] at h
    rw [sq_sqrt (dot_self_nonneg _),← add_assoc,add_assoc ((z+c i)^2)]
    refine h.trans (le_of_eq (Ex_congr fun y => Ex_congr fun w => ?_))
    rw [lin_split,front_append,back_append]
    congr 1
    ring
  refine le_trans ?_ (avg_mono hs)
  rw [avg_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  refine le_trans ?_ (avg_norm (fun i => z+c i) (fun i => √(dot (D i) (D i)))
    (add_nonneg (dot_self_nonneg b) ha))
  apply sqrt_le_sqrt
  rw [avg_add,avg_const,hm.first,hv]
  linarith only [match_sq hm hv hr]

variable {i j k q : ℕ}

structure Noise (i j k q : ℕ) where
  u : Fin i → ℝ
  v : Fin j → ℝ
  w : Fin k → ℝ
  b : Fin q → ℝ
  hu : μ u = 0
  hv : μ v = 0
  hw : μ w = 0

namespace Noise
variable (N : Noise i j k q) (x : Cube i) (y : Cube j) (z : Cube k)

def size := dot N.u N.u + dot N.v N.v + dot N.w N.w + dot N.b N.b

def draw (f : ℝ → ℝ) := avg fun σ => avg fun τ => avg fun ρ => Ex fun d =>
  f (lin N.u (shuffle σ x) + lin N.v (shuffle τ y) + lin N.w (shuffle ρ z) + lin N.b d)

lemma mono {f g : ℝ → ℝ} (h : ∀ a, f a ≤ g a) : N.draw x y z f ≤ N.draw x y z g :=
  avg_mono fun _ => avg_mono fun _ => avg_mono fun _ => Ex_mono fun _ => h _

lemma affine (a b : ℝ) : N.draw x y z (fun t => a+b*t) = a := by
  simp only [draw,Ex_add,Ex_mul_left,Ex_const,mean_lin,avg_add,avg_mul,avg_const,avg_lin,
    N.hu,N.hv,N.hw,zero_mul,add_zero,mul_zero]

lemma support {r : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (hx : Rate i (total x) r) (hy : Rate j (total y) r) (hz : Rate k (total z) r) (s : ℝ) :
    √(s^2 + 2*r*N.size) / √2 ≤ N.draw x y z (fun a => |s+a|) := by
  have hu := dot_self_nonneg N.u
  have hv := dot_self_nonneg N.v
  have hw := dot_self_nonneg N.w
  have hb := dot_self_nonneg N.b
  have h := (((start N.b).step hb N.hw hz).step (by positivity) N.hv hy).step
    (by positivity) N.hu hx (0 : Fin 0 → ℝ) s
  rw [ex_empty,dot_zero_left,lin_zero,add_zero,add_zero] at h
  refine le_trans ?_ (h.trans (le_of_eq ?_))
  · apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply sqrt_le_sqrt
    unfold size
    linarith only [mul_le_mul_of_nonneg_right hr' hb]
  · simp only [layer,shifted,draw,add_assoc]

end Noise
end
end Halfspace.Two.Event
