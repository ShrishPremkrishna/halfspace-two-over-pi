import Half.ListDrift
import Half.TestMinorant
import Half.TestUniform
import Half.TestAggregates

/-! # The scalar test: an exact law and one shifted cosine

The mean, the drift and the tie probability are exact. Only the
absolute moment on ties is estimated, by one shifted cosine whose
bound J is supplied by shared tables. No certificate is needed. -/
namespace Halfspace.Two.Test.Full
open Finset Real

def fold (f : ℕ → ℕ) : Groups → ℕ
  | [] => 0
  | p::g => p.2 * f p.1 + fold f g

lemma fold_cast (f : ℕ → ℕ) (g : Groups) :
    ((fold f g : ℕ) : ℤ) = groupSum g fun a => (f a : ℤ) := by
  induction g with
  | nil => simp [fold,groupSum]
  | cons p g ih =>
    rw [fold,Nat.cast_add,ih]
    simp [groupSum]

lemma groupSum_congr {g : Groups} {f h : ℕ → ℤ} (he : ∀ p ∈ g, f p.1 = h p.1) :
    groupSum g f = groupSum g h := by
  unfold groupSum
  congr 1
  exact List.map_congr_left fun p hp => by rw [he p hp]

/-- The middle digit plus twice the lower digits. -/
def reading (B S x : ℕ) : ℕ := 2*(x%S%(B-1)) + x/S%B
def marking (B P a : ℕ) : ℕ := P + P/(B^a+1)*(B^a-1)
def gap (x y : ℕ) : ℕ := (x-y)+(y-x)

lemma gap_sq (x y : ℕ) : ((gap x y : ℕ) : ℤ)^2 = ((x:ℤ)-y)^2 := by
  unfold gap
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

lemma corr_reading (g : Groups) (a : ℕ) :
    corr g a = (reading (base g) (base g^center g) (ordinary g) : ℤ) -
      reading (base g) (base g^center g) (marking (base g) (ordinary g) a) := by
  unfold corr strictCount tieCount below digit reading marking markOne
  push_cast
  ring

/-- Newton steps for a square root. Nothing about the result is used. -/
def newton : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | f+1, x, s => newton f x ((x/s+s)/2)

/-- An upper bound for the root of x, whatever the guess s. -/
def rootBy (x s : ℕ) : ℕ := (x/s+s)/2+1

lemma rootBy_valid (x : ℕ) {s : ℕ} (hs : 0 < s) : x ≤ rootBy x s ^ 2 := by
  have h₁ : x < (x/s+1)*s := by
    have h := Nat.lt_div_mul_add hs (a := x)
    linarith only [h]
  have h₂ : x/s+s+1 ≤ 2*rootBy x s := by unfold rootBy; omega
  have h₃ := Nat.pow_le_pow_left h₂ 2
  zify at *
  nlinarith only [h₁,h₃,sq_nonneg ((x:ℤ)/s+1-s)]

def rootGuess (x : ℕ) : ℕ :=
  let h := Nat.log2 x / 2
  (newton 5 (x / 2^(2*(h-24))) (2^(h-(h-24))) + 1) * 2^(h-24)

structure Law where
  n : ℕ
  d : ℕ
  N : ℕ
  M : ℕ
  e : ℕ

def lawOf (g : Groups) : Law :=
  let B := base g
  let S := B^center g
  let P := ordinary g
  let v := reading B S P
  let c := fun a => v - reading B S (marking B P a)
  let d := fold (fun a => a^2) g
  let M := fold (fun a => a*c a) g
  let E := fold (fun a => gap (d*c a) (a*M) ^ 2) g
  ⟨2^size g,d,P/S%B,M,rootBy E (rootGuess E)⟩

def lawGuard (g : Groups) : Bool :=
  let B := base g
  let S := B^center g
  let P := ordinary g
  let v := reading B S P
  decide (total g = 2*center g ∧ 0 < fold (fun a => a^2) g ∧ 0 < P/S%B) &&
    g.all fun p => Nat.ble (reading B S (marking B P p.1)) v

structure LawValid (g : Groups) (L : Law) : Prop where
  even : total g = 2*center g
  n : L.n = 2^size g
  d : (L.d : ℤ) = energy g
  pos : 0 < L.d
  N : L.N = count g
  tie : 0 < L.N
  M : (L.M : ℤ) = first g
  e : errSq g ≤ (L.e : ℤ)^2

lemma law_valid {g : Groups} (h : lawGuard g = true) : LawValid g (lawOf g) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨he,hd,hN⟩ := of_decide_eq_true ha
  let c := fun a => reading (base g) (base g^center g) (ordinary g) -
    reading (base g) (base g^center g) (marking (base g) (ordinary g) a)
  have hc (p : ℕ × ℕ) (hp : p ∈ g) : (c p.1 : ℤ) = corr g p.1 := by
    have hh := Nat.le_of_ble_eq_true (List.all_eq_true.mp hb p hp)
    rw [corr_reading]
    exact Nat.cast_sub hh
  have hd' : ((lawOf g).d : ℤ) = energy g := by
    change ((fold (fun a => a^2) g : ℕ) : ℤ) = _
    rw [fold_cast]; simp [energy]
  have hM : ((lawOf g).M : ℤ) = first g := by
    change ((fold (fun a => a*c a) g : ℕ) : ℤ) = _
    rw [fold_cast,first]
    exact groupSum_congr fun p hp => by push_cast; rw [hc p hp]
  refine ⟨he,rfl,hd',hd,rfl,hN,hM,?_⟩
  let E := fold (fun a => gap ((lawOf g).d*c a) (a*(lawOf g).M) ^ 2) g
  have hE : (E : ℤ) = errSq g := by
    unfold E
    rw [fold_cast,errSq]
    exact groupSum_congr fun p hp => by
      push_cast
      rw [gap_sq,diff,← hd',← hM,← hc p hp]
      push_cast
      ring
  rw [← hE]
  exact_mod_cast rootBy_valid E (s := rootGuess E) (by unfold rootGuess; positivity)

noncomputable section
variable {n : ℕ} {w : Fin n → ℕ} {g : Groups} {z J e : ℝ}

theorem shift_stable (hw : Matches w g) (he : total g = 2*center g)
    (hd : 0 < energy g) (hN : 0 < count g) (hz : 0 < z) (he₀ : 0 ≤ e)
    (herr : (errSq g : ℝ) ≤ e^2)
    (hs : ∀ v, dot (vec (block w)) v = 0 → dot v v = 1 → shifted (block w) v z ≤ J)
    (hc : (energy g : ℝ) + 0.245 + 0.70/(0.725*z)*J <
      normFactor (block w) * ((first g : ℝ)/2^size g + 0.70/(0.725*z)*((count g : ℝ)/2^size g) -
        0.70*(e/((energy g : ℝ)*2^size g)))) : Stable (block w) 0.70 := by
  let k := block w
  have hm : mass k = energy g := hw.energy_eq
  have hd' : 0 < (energy g : ℝ) := by exact_mod_cast hd
  have hp : 0 < mass k := by rw [hm]; exact hd'
  have hn := norm_pos hp
  have hprob : prob k = (count g : ℝ)/2^size g := hw.prob_eq he
  let q := e/((energy g : ℝ)*2^size g)
  let Y := -q + (normFactor k * prob k - J)/(0.725*z)/normFactor k
  refine radial (Y := Y) hp (by norm_num) le_rfl ?_ ?_ ?_
  · intro h
    have h₀ := prob_zero h
    rw [hprob] at h₀
    exact absurd h₀ (by positivity)
  · apply lt_of_mul_lt_mul_left _ hn.le
    apply lt_of_le_of_lt (target_upper hp _)
    have hy : normFactor k * (0.70*Y) =
        0.70/(0.725*z)*(normFactor k * prob k-J) - normFactor k*(0.70*q) := by
      unfold Y
      field_simp
      ring
    rw [mul_add,hy,hw.first_eq he,hm,hprob]
    linarith only [hc]
  intro v ho hv
  have hu := tied_mono (k := k) fun x _ => simple_minorant (z*lin v x)
  simp only [abs_mul,abs_of_pos hz,← mul_assoc] at hu
  rw [tied_sub,tied_mul] at hu
  change normFactor k * prob k - shifted k v z ≤ 0.725*z * tied k (fun x => |lin v x|) at hu
  have hy := (div_le_iff₀ (show 0 < 0.725*z by positivity)).mpr
    (show normFactor k * prob k - J ≤ tied k (fun x => |lin v x|) * (0.725*z) by
      linarith only [hu,hs v ho hv])
  have h₁ : (normFactor k * prob k - J)/(0.725*z)/normFactor k ≤
      ties k (fun x => |lin v x|) := by
    rw [div_le_iff₀ hn]
    unfold tied at hy
    linarith only [hy]
  have h₂ : -q ≤ drift k v := by
    apply (abs_le.mp (abs_le_of_sq_le_sq _ (by unfold q; positivity : 0 ≤ q))).1
    refine (list_drift_sq hw he hd ho hv).trans ?_
    unfold q
    rw [div_pow]
    gcongr
  exact add_le_add h₂ h₁

/-- The comparison in natural numbers. The shift is Z/100 and its bound j/10⁶. -/
def lawTest (L : Law) (Z j : ℕ) : Bool :=
  Nat.ble (2*10^14*((290000*Z*L.d+71050*Z+28*j)*L.d*L.n)^2+1)
    (314159265358979*L.d*(1000*(290*Z*L.d*L.M+28000*L.d*L.N-203*Z*L.e))^2)

theorem lawTest_stable {Z j : ℕ} {L : Law} (hw : Matches w g) (hL : LawValid g L)
    (hZ : 0 < Z) (hc : lawTest L Z j = true)
    (hs : ∀ v, dot (vec (block w)) v = 0 → dot v v = 1 →
      shifted (block w) v ((Z:ℝ)/100) ≤ (j:ℝ)/1000000) : Stable (block w) 0.70 := by
  have hh := Nat.le_of_ble_eq_true hc
  let A := 290*Z*L.d*L.M+28000*L.d*L.N
  let s := 203*Z*L.e
  have hle : s ≤ A := by
    by_contra! hn
    change _ ≤ 314159265358979*L.d*(1000*(A-s))^2 at hh
    rw [Nat.sub_eq_zero_of_le hn.le] at hh
    simp at hh
  change _ ≤ 314159265358979*L.d*(1000*(A-s))^2 at hh
  have hd' : (L.d:ℝ) = energy g := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hL.d
  have hM' : (L.M:ℝ) = first g := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hL.M
  have hN' : (L.N:ℝ) = count g := by exact_mod_cast hL.N
  have hn' : (L.n:ℝ) = 2^size g := by exact_mod_cast hL.n
  have hd : 0 < (L.d:ℝ) := by exact_mod_cast hL.pos
  have hZ' : 0 < (Z:ℝ) := by exact_mod_cast hZ
  have hn : 0 < (L.n:ℝ) := by rw [hn']; positivity
  have hq : 2*10^14*((290000*(Z:ℝ)*L.d+71050*Z+28*j)*L.d*L.n)^2 <
      314159265358979*L.d*(1000*((A:ℝ)-s))^2 := by
    have h := Nat.lt_of_succ_le hh
    have h' : ((2*10^14*((290000*Z*L.d+71050*Z+28*j)*L.d*L.n)^2 : ℕ):ℝ) <
        ((314159265358979*L.d*(1000*(A-s))^2 : ℕ):ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hle] at h'
    norm_num at h' ⊢
    exact h'
  refine shift_stable (z := (Z:ℝ)/100) (J := (j:ℝ)/1000000) (e := L.e) hw hL.even
    (by exact_mod_cast hL.d ▸ (by exact_mod_cast hL.pos : (0:ℤ) < L.d)) (hL.N ▸ hL.tie)
    (by positivity) (by positivity) (by exact_mod_cast hL.e) hs ?_
  rw [← hd',← hM',← hN',← hn']
  have hA : (A:ℝ) = 290*Z*L.d*L.M+28000*L.d*L.N := by unfold A; push_cast; rfl
  have hS : (s:ℝ) = 203*Z*L.e := by unfold s; push_cast; rfl
  have hAs : (0:ℝ) ≤ (A:ℝ)-s := sub_nonneg.mpr (by exact_mod_cast hle)
  have hr : (L.M:ℝ)/L.n + 0.70/(0.725*((Z:ℝ)/100))*((L.N:ℝ)/L.n) - 0.70*((L.e:ℝ)/(L.d*L.n)) =
      ((A:ℝ)-s)/(290*Z*L.d*L.n) := by
    rw [hA,hS]
    field_simp
    ring
  have hl : (L.d:ℝ) + 0.245 + 0.70/(0.725*((Z:ℝ)/100))*((j:ℝ)/1000000) =
      (290000*(Z:ℝ)*L.d+71050*Z+28*j)/(290000*Z) := by
    field_simp
    ring
  rw [hr,hl]
  apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (show 0 ≤ normFactor (block w) from sqrt_nonneg _)
    (by positivity))
  have hnf : normFactor (block w)^2 = π*L.d/2 := by
    rw [hd',← hw.energy_eq]
    exact norm_sq (by rw [hw.energy_eq,← hd']; exact hd)
  rw [mul_pow,hnf]
  have hπ : (314159265358979 : ℝ) ≤ 10^14 * π := by linarith [pi_gt_d20]
  have hb := hq.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hπ hd.le) (sq_nonneg (1000*((A:ℝ)-s))))
  rw [div_pow,div_pow,div_lt_iff₀ (by positivity)]
  have he : π*L.d/2*(((A:ℝ)-s)^2/(290*Z*L.d*L.n)^2)*(290000*(Z:ℝ))^2 =
      10^14*π*L.d*(1000*((A:ℝ)-s))^2/(2*10^14*(L.d*L.n)^2) := by
    field_simp
    ring
  rw [he,lt_div_iff₀ (by positivity)]
  linarith only [hb]

end
end Halfspace.Two.Test.Full
