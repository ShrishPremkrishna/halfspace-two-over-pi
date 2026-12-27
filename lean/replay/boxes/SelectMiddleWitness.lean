import Half.BoxJoin

/-! Generator only. Emit candidates for the small kernel equalities. -/
open Halfspace.Two.Sel.Middle
open Halfspace.Two.Sel.Middle.Join

def outBlocks (kind : String) (f : Nat → Nat) (n b : Nat) : IO Unit := do
  for k in [:(n+b-1)/b] do
    let start := k*b
    let count := min (n-start) b
    IO.println s!"{kind} {start} {count} {block f start count}"

def emitCommon : IO Unit := do
  IO.println s!"floor {floorLower}"
  for t in lines do
    IO.println s!"line {t.k} {t.c}"
  outBlocks "g" gPart 50 5

def failingIndex (a : Param) (l r : Nat) : Nat := Id.run do
  for j in [:3500] do
    if !(centerMass a l r ((a.last+1)*grid) (2*j+4)) then return j
  return 3500

def emitBox (d : BoxData) : IO Unit := do
  let a := params d
  let l := basis a true
  let r := basis a false
  let rows := buildRows a l r radCuts d.pots
  let bound := initialBound rows
  IO.println s!"box {d.hlo} {d.hhi} {d.blo} {d.bhi} {a.last} {bound} {rows.length}"
  for x in l.kernels do IO.println s!"left {x}"
  for x in r.kernels do IO.println s!"right {x}"
  for row in rows do
    let fail := if a.b < 160000 then failingIndex a row.l row.r else 0
    IO.println s!"row {row.l} {row.r} {row.start} {row.gs} {row.endR} {row.startL} {fail}"
  let w := budgetStep d
  for k in [:ceilQ (d.bhi-d.blo) w] do
    let b := d.blo+w*k
    let B := min (b+w) d.bhi
    let N := budgetN d
    IO.println s!"credit {N} {b} {B} {credit N d.hlo d.hhi b B}"
    outBlocks "origin" (originF N d.hlo b B) (3*N) 500
    outBlocks "weak" (weakF d.hhi b B) (2800-first d.hhi b B) 500

def readWords (input : IO.FS.Stream) : IO (List Nat) := do
  let line ← input.getLine
  if line.isEmpty then return []
  return (line.trimAscii.toString.splitOn " ").map (·.toNat!)

def main : IO Unit := do
  let input ← IO.getStdin
  emitCommon
  repeat
    let header ← readWords input
    if header.isEmpty then break
    let [h,H,b,B,_,n] := header | throw (IO.userError "bad header")
    let mut ps := #[]
    for _ in [:n] do
      let start::indices ← readWords input | throw (IO.userError "bad pot")
      let words ← readWords input
      ps := ps.push (Pot.mk start (indices.map fun i => words[i]!))
    emitBox ⟨h,H,b,B,ps.toList⟩
    (← IO.getStdout).flush
