import Half.BoxCheck

/-! Table inputs for the C++ proposal generator, evaluated outside the kernel. -/
open Halfspace.Two.Sel.Middle

def main : IO Unit := do
  IO.println s!"{ceilQ (grid <<< 80) (797884*AA)} {floorLower}"
  for i in [:10001] do
    IO.println (ceilQ (baseWeight i * AA) (T*T))
  for i in [:5001] do
    IO.println s!"{gPower i 2} {gPower i 4} {gPower i 6}"
  IO.println lines.length
  for t in lines do IO.println s!"{t.k} {t.c}"
  IO.println (radCuts.length-1)
  for x in radCuts.dropLast do
    IO.println (x*1000)
    for j in [:212] do IO.println (gauss ((x*1000)^2+(j*grid)^2))
