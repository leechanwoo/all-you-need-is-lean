import AllYouNeedIsLean

open AllYouNeedIsLean AllYouNeedIsLean.STLC AllYouNeedIsLean.Core
open Term

def requireOk (x : Except String α) : IO α :=
  match x with
  | .ok v => pure v
  | .error msg => throw (IO.userError msg)

def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def testTerm (t : Term) : IO Unit := do
  let text := Codec.showTerm t
  let ir ← requireOk (Codec.translate "encode" text)
  let back ← requireOk (Codec.translate "decode" ir)
  ensure (back == text) s!"roundtrip: {text}"
  let x ← requireOk (Codec.readAll Codec.tree ir)
  ensure (x == encode t && check [] x == inferTy [] t) s!"typing: {text}"
  ensure (next? x == (step? t).map encode) s!"step: {text}"
  if inferTy [] t == some .bool then
    let expected := lit (closed t .bool)
    ensure (runSource 512 t == some expected) s!"source vs denotation: {text}"
    ensure (runCore 512 x == some (encode expected)) s!"Core vs denotation: {text}"

/-- Count each term constructor as one. The finite annotation alphabet is fixed. -/
def terms : Nat → List Term
  | 0 => []
  | 1 => [var 0, var 1, lit false, lit true]
  | n+2 => Id.run do
    let mut out := []
    for body in terms (n+1) do
      for a in [Ty.bool, Ty.arr .bool .bool] do
        out := lam a body :: out
    for i in List.range (n+1) do
      for f in terms (i+1) do
        for x in terms (n-i) do
          out := app f x :: out
        for j in List.range (n-i) do
          for l in terms (j+1) do
            for r in terms (n-i-j-1) do
              out := branch f l r :: out
    return out
decreasing_by all_goals simp_all [List.mem_range] <;> omega

def draw (bound : Nat) : StateM Nat Nat := do
  let n := (1664525 * (← get) + 1013904223) % 4294967296
  set n
  return (n / 256) % bound

/-- All free variables in the generator context have Bool type. -/
def gen (ctx : Nat) : Nat → StateM Nat Term
  | 0 => do
    let k ← draw (ctx+2)
    return if k < ctx then var k else lit (k == ctx)
  | n+1 => do
    match ← draw 5 with
    | 0 => return branch (← gen ctx n) (← gen ctx n) (← gen ctx n)
    | 1 => return app (lam .bool (← gen (ctx+1) n)) (← gen ctx n)
    | 2 => return app (lam (.arr .bool .bool) (app (var 0) (app (var 0) (lit false)))) (lam .bool (← gen (ctx+1) n))
    | 3 => return app (lam .bool (branch (var 0) (lit false) (lit true))) (← gen ctx n)
    | _ => gen ctx 0

def main : IO Unit := do
  for bad in ["", "if true false", "app true true", "lam bool var 1", "var -1",
              "true false", "if true false lam bool true", "app lam bool var 0 lam bool true"] do
    ensure ((Codec.translate "lean" bad).isOk == false) s!"accepted {bad}"
  for bad in ["atom 2", "binder slot 0 atom 1", "slot", "slot 1 atom 0"] do
    ensure (!(Codec.translate "decode" bad).isOk) s!"decoded {bad}"
  let witness := app (lam .bool (var 0)) (lit false)
  ensure (!(Codec.emit witness 0).isOk) "accepted exhausted run"
  ensure ((Codec.emit witness 1).isOk) "rejected one step"
  ensure (beta (lam .bool (var 1)) (var 0) == lam .bool (var 1)) "captured variable"
  let mut count := 0
  for n in [1:6] do
    for t in terms n do
      testTerm t
      count := count + 1
  ensure (count == 1324) "incomplete enumeration"
  IO.eprintln s!"exhaustive: {count} terms"
  let mut seed := 20261217
  IO.println "import AllYouNeedIsLean"
  for i in [:10000] do
    let (t, seed') := (gen 0 (1 + i % 5)).run seed
    seed := seed'
    ensure (inferTy [] t == some .bool) "generator produced a non-Bool"
    testTerm t
    if i < 32 then
      let text ← requireOk (Codec.emit t 512)
      let ns := s!"Sample{i}"
      IO.println ((text.replace "import AllYouNeedIsLean" "").replace "Generated" ns)
      IO.println s!"example : {ns}.result = .lit {@toString Bool _ (closed t .bool)} := rfl"
  IO.eprintln "seed 20261217: 10000 typed terms, 32 emitted proofs"
