import Half.ListPairCheck

namespace Halfspace.Two.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private def pairSample0 : PairCert :=
  ⟨3,1,1,2,[(2,6)],1000000000,18181818181,3636363636,2696799450,935819201,926458750,1900000000,530464892,[(3,3,1068)]⟩
theorem pairSample0_stable {n : ℕ} {k : Fin n → ℤ}
    (h : Two.Matches k ⟨1,5,1,0,0,700⟩) : Stable k 0.70 :=
  checked_pair (c := pairSample0) (matches_row h) (by decide +kernel)

private def pairSample1 : PairCert :=
  ⟨1,1,-1,2,[(2,10),(4,1)],1000000000,448000000000,0,168000000001,707106782,805609474,1733000000,304474006,[]⟩
theorem pairSample1_stable {n : ℕ} {k : Fin n → ℤ}
    (h : Two.Matches k ⟨2,9,0,1,0,700⟩) : Stable k 0.70 :=
  checked_pair (c := pairSample1) (matches_row h) (by decide +kernel)

private def pairSample2 : PairCert :=
  ⟨5,1,1,4,[(2,28),(4,1)],1000000000,72566472000000000,12302424000000000,14615922670140261,791256569,840743108,1733000000,226300607,[]⟩
theorem pairSample2_stable {n : ℕ} {k : Fin n → ℤ}
    (h : Two.Matches k ⟨1,28,0,0,1,700⟩) : Stable k 0.70 :=
  checked_pair (c := pairSample2) (matches_row h) (by decide +kernel)

end Halfspace.Two.Test
