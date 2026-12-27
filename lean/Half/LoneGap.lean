import Half.LoneBoxes

/-! # Clear the positive denominators in the support comparison -/
namespace Halfspace.Two.Lone
open Real
noncomputable section

def target (m num den c : ℝ) := num/(100000*den) + 2*1.41422*c/(m+4)

private lemma scale_second {m q : ℝ} (hm : 0 < m) (hg : 0 < gamma m q)
    (H B A c : ℝ) :
    ((7*H*B)^2*denom m + 2*(7*H*B)*(7*e m q)*(H*A))*(4*(49*gamma m q)*m) +
    4*(49*gamma m q)*((49*a0 m q)*m-49*gamma m q)*(H*A)^2 +
    (4*(49*gamma m q)*(49*k m q)+(49*j m q)^2)*m*(H*c^2)*(H*A) =
    49*H^2*(4*(49*gamma m q)*m)*upper m q B A c := by
  unfold upper
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma gap_factor {m q den : ℝ} (hm : 0 < m) (hg : 0 < gamma m q) (hd : 0 < den)
    (num W A F c : ℝ) (he : A+F+m*c^2/(m+4) = 1) :
    let H := (m+4)*W^2*(A+F)
    let B := F+A+q*c^2
    gap m (7*q) num den (W*c) W A (A+F) =
      (7*H)^3 * (4*(49*gamma m q)*m) * (m+4) * (100000*den)^2 *
      (first m q B A ^ 3 -
        (target m num den c ^ 2 - (1-q)*c^2)*upper m q B A c*denom m ^ 2) := by
  intro H B
  have hE : (2*(7*q)*(m-2)-7*m)*(m-3) = 7*e m q := by unfold e; ring
  have ha : 98*m^2+(6*(7*q)^2-441)*m+294-84*(7*q)-18*(7*q)^2 = 49*a0 m q := by
    unfold a0; ring
  have hG : (28*(7*q)-2*(7*q)^2)*m^2+(22*(7*q)^2-140*(7*q)-98)*m-48*(7*q)^2 =
      49*gamma m q := by unfold gamma; ring
  have hj : 8*(7*q)*((7*q-7)*m^2+(21-7*(7*q))*m+12*(7*q)) = 49*j m q := by
    unfold j; ring
  have hk : 8*(7*q)^2*(m-2)*(m-3) = 49*k m q := by unfold k; ring
  have hX : (m+4)*W^2-m*(W*c)^2 = H := by
    field_simp at he
    unfold H
    linarith only [congrArg (W^2 * ·) he]
  have hY : (7*H+7*q*(m+4)*(W*c)^2)*(A+F) = 7*H*B := by unfold B H; ring
  have hI : 7*H*B*denom m+7*e m q*(H*A) = 7*H*first m q B A := by unfold first; ring
  have hJ := scale_second hm hg H B A c
  have hT : 7*(num*(m+4)*W+2*141422*(W*c)*den)^2 -
      (7-7*q)*(W*c)^2*(m+4)^2*(100000*den)^2 =
      7*W^2*(m+4)^2*(100000*den)^2*(target m num den c^2-(1-q)*c^2) := by
    unfold target
    field_simp
    ring
  dsimp only [gap,formula]
  simp only [Nat.cast_ofNat,Nat.cast_one]
  rw [hE,ha,hG,hj,hk,hX,hY,← denom,hI,hT]
  rw [show ∀ z : ℝ, z*(W*c)^2*(m+4)*(A+F) = z*(H*c^2) by intro z; unfold H; ring,hJ]
  unfold H
  ring

end
end Halfspace.Two.Lone
