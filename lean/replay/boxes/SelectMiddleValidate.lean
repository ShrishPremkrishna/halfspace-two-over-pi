import Half.BoxCheck

/-! Run the checker on all candidate inputs, without kernel replay.
Use the same credit formulas with finer meshes only when the default fails. -/
open Halfspace.Two.Sel.Middle

def lowCredit (d : BoxData) (N step : Nat) : Nat := Id.run do
  let mut result := Q
  for k in [:ceilQ (d.bhi-d.blo) step] do
    let b := d.blo+step*k
    result := min result (credit N d.hlo d.hhi b (min (b+step) d.bhi))
  return result

def validate (d : BoxData) (expected : Nat) (mode : String) : IO Unit := do
  if mode == "final" then
    IO.println s!"{d.hlo} {d.hhi} {d.blo} {d.bhi} {budgetN d} {budgetStep d} {check d}"
    (← IO.getStdout).flush
    return
  let a := params d
  let left := basis a true
  let right := basis a false
  let rows := buildRows a left right radCuts d.pots
  let bound := if mode == "credit" then expected else initialBound rows
  let ok := if mode == "credit" then true else
    validBox d && bound == expected && rows.all (boundary a bound) &&
    rows.all (sourceOK a lines left right rows)
  let mut low := 0
  let mut n := 0
  let mut step := 0
  for (N,w) in [(2000,10),(2000,5),(2000,4),(4000,4),(4000,2),(8000,1)] do
    n := N
    step := w
    low := lowCredit d N w
    if low > bound*100 then break
  IO.println s!"{d.hlo} {d.hhi} {d.blo} {d.bhi} {bound} {n} {step} {low} {ok} {decide (low > bound*100)}"
  (← IO.getStdout).flush

def readNums (input : IO.FS.Stream) : IO (List Nat) := do
  let line ← input.getLine
  if line.isEmpty then return []
  return (line.trimAscii.toString.splitOn " ").map (·.toNat!)

def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let header ← readNums input
    if header.isEmpty then break
    let [h,H,b,B,bound,n] := header | throw (IO.userError "bad header")
    let mut ps := #[]
    for _ in [:n] do
      let start::indices ← readNums input | throw (IO.userError "bad pot")
      let words ← readNums input
      ps := ps.push (Pot.mk start (indices.map fun i => words[i]!))
    validate ⟨h,H,b,B,ps.toList⟩ bound (args.headD "full")
