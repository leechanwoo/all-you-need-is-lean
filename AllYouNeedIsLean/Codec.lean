import AllYouNeedIsLean.Backend

namespace AllYouNeedIsLean.Codec
open STLC Core

-- Whitespace-separated prefix grammar. Constructors have fixed arities.
abbrev Tokens := List String
abbrev Parse (α : Type) := Except String (α × Tokens)

def tokens (s : String) : Tokens :=
  (s.splitToList Char.isWhitespace).filter (· != "")

def number (s : String) : Except String Nat :=
  match s.toNat? with
  | some i => .ok i
  | none => .error s!"expected natural number, got {s}"

def ty : Nat → Tokens → Except String (Ty × Tokens)
  | _+1, "bool" :: ts => return (.bool, ts)
  | n+1, "arr" :: ts => do
    let (a, ts) ← ty n ts
    let (b, ts) ← ty n ts
    return (.arr a b, ts)
  | _, _ => throw "expected bool or arr"

def term : Nat → Tokens → Except String (Term × Tokens)
  | _+1, "true" :: ts => return (.lit true, ts)
  | _+1, "false" :: ts => return (.lit false, ts)
  | _+1, "var" :: i :: ts => return (.var (← number i), ts)
  | n+1, "lam" :: ts => do
    let (a, ts) ← ty n ts
    let (t, ts) ← term n ts
    return (.lam a t, ts)
  | n+1, "app" :: ts => do
    let (f, ts) ← term n ts
    let (x, ts) ← term n ts
    return (.app f x, ts)
  | n+1, "if" :: ts => do
    let (c, ts) ← term n ts
    let (l, ts) ← term n ts
    let (r, ts) ← term n ts
    return (.branch c l r, ts)
  | _, _ => throw "expected STLC term"

def tree : Nat → Tokens → Except String (Tree × Tokens)
  | _+1, "atom" :: i :: ts => return (.atom (← number i), ts)
  | _+1, "slot" :: i :: ts => return (.slot (← number i), ts)
  | n+1, "binder" :: ts => do
    let (a, ts) ← tree n ts
    let (b, ts) ← tree n ts
    return (.binder a b, ts)
  | n+1, "pair" :: ts => do
    let (f, ts) ← tree n ts
    let (x, ts) ← tree n ts
    return (.pair f x, ts)
  | n+1, "select" :: ts => do
    let (c, ts) ← tree n ts
    let (l, ts) ← tree n ts
    let (r, ts) ← tree n ts
    return (.select c l r, ts)
  | _, _ => throw "expected Core tree"

def readAll (parse : Nat → Tokens → Parse α) (s : String) : Except String α := do
  let ts := tokens s
  let (a, []) ← parse ts.length ts | throw "trailing input"
  return a

def showTy : Ty → String
  | .bool => "bool"
  | .arr a b => s!"arr {showTy a} {showTy b}"

def showTerm : Term → String
  | .lit b => toString b
  | .var i => s!"var {i}"
  | .lam a t => s!"lam {showTy a} {showTerm t}"
  | .app f x => s!"app {showTerm f} {showTerm x}"
  | .branch c l r => s!"if {showTerm c} {showTerm l} {showTerm r}"

def showTree : Tree → String
  | .atom i => s!"atom {i}"
  | .slot i => s!"slot {i}"
  | .binder a t => s!"binder {showTree a} {showTree t}"
  | .pair f x => s!"pair {showTree f} {showTree x}"
  | .select c l r => s!"select {showTree c} {showTree l} {showTree r}"

def leanTy : Ty → String
  | .bool => ".bool"
  | .arr a b => s!"(.arr {leanTy a} {leanTy b})"

def leanTerm : Term → String
  | .lit b => s!"(.lit {b})"
  | .var i => s!"(.var {i})"
  | .lam a t => s!"(.lam {leanTy a} {leanTerm t})"
  | .app f x => s!"(.app {leanTerm f} {leanTerm x})"
  | .branch c l r => s!"(.branch {leanTerm c} {leanTerm l} {leanTerm r})"

def leanTree : Tree → String
  | .atom i => s!"(.atom {i})"
  | .slot i => s!"(.slot {i})"
  | .binder a t => s!"(.binder {leanTree a} {leanTree t})"
  | .pair f x => s!"(.pair {leanTree f} {leanTree x})"
  | .select c l r => s!"(.select {leanTree c} {leanTree l} {leanTree r})"

/-- Emit constructor syntax only. No raw input is spliced into Lean code. -/
def emit (t : Term) (fuel : Nat) : Except String String := do
  let some A := inferTy [] t | throw "open or ill-typed term"
  let x := encode t
  let some v := runSource fuel t | throw "evaluation budget exhausted"
  unless runCore fuel x == some (encode v) do throw "translation disagreement"
  return s!"import AllYouNeedIsLean
open AllYouNeedIsLean AllYouNeedIsLean.STLC AllYouNeedIsLean.Core
namespace Generated

def original : Term := {leanTerm t}
def program : Tree := {leanTree x}
def result : Term := {leanTerm v}

theorem typed : Typed [] original {leanTy A} := sound rfl
theorem recovered : decode program = some original := rfl
theorem verified : Steps original result ∧ Value result ∧ Reach program (encode result) :=
  certify (n := {fuel}) rfl rfl

#eval (((runCore {fuel} program).bind decode).map Codec.showTerm).getD \"no result\"
end Generated"

def translate (cmd input : String) (fuel : Nat := 512) : Except String String := do
  match cmd with
  | "encode" => return showTree (encode (← readAll term input))
  | "decode" =>
    let some t := decode (← readAll tree input) | throw "invalid STLC encoding"
    return showTerm t
  | "lean" => emit (← readAll term input) fuel
  | _ => throw "expected encode, decode or lean"

end AllYouNeedIsLean.Codec
