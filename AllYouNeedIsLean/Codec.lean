import AllYouNeedIsLean.Parser

namespace AllYouNeedIsLean.Codec
open STLC Core

def showTy : Ty → String
  | .bool => "bool"
  | .arr a b => "arr" ++ " " ++ (showTy a) ++ " " ++ (showTy b)

def showTerm : Term → String
  | .lit b => toString b
  | .var i => "var" ++ " " ++ (toString i)
  | .lam a t => "lam" ++ " " ++ (showTy a) ++ " " ++ (showTerm t)
  | .app f x => "app" ++ " " ++ (showTerm f) ++ " " ++ (showTerm x)
  | .branch c l r => "if" ++ " " ++ (showTerm c) ++ " " ++ (showTerm l) ++ " " ++ (showTerm r)

def showTree : Tree → String
  | .atom i => "atom" ++ " " ++ (toString i)
  | .slot i => "slot" ++ " " ++ (toString i)
  | .binder a t => "binder" ++ " " ++ (showTree a) ++ " " ++ (showTree t)
  | .pair f x => "pair" ++ " " ++ (showTree f) ++ " " ++ (showTree x)
  | .select c l r => "select" ++ " " ++ (showTree c) ++ " " ++ (showTree l) ++ " " ++ (showTree r)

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

def render (t : Term) (x : Tree) (v : Term) (A : Ty) (fuel : Nat) : String :=
  s!"import AllYouNeedIsLean
open AllYouNeedIsLean AllYouNeedIsLean.STLC AllYouNeedIsLean.Core
namespace Generated
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def original : Term := {leanTerm t}
def program : Tree := {leanTree x}
def result : Term := {leanTerm v}

theorem typed : Typed [] original {leanTy A} := sound rfl
theorem recovered : decode program = some original := rfl
theorem verified : Steps original result ∧ Value result ∧ Reach program (encode result) :=
  certify (n := {fuel}) rfl rfl

#eval (((runCore {fuel} program).bind decode).map Codec.showTerm).getD \"no result\"
end Generated"

/-- Emit constructor syntax only. No raw input is spliced into Lean code. -/
def emit (t : Term) (fuel : Nat) : Except String String := do
  let some A := inferTy [] t | throw "open or ill-typed term"
  let x := encode t
  let some v := runSource fuel t | throw "evaluation budget exhausted"
  unless runCore fuel x == some (encode v) do throw "translation disagreement"
  return render t x v A fuel

def translate (cmd input : String) (fuel : Nat := 512) : Except String String := do
  match cmd with
  | "encode" => return showTree (encode (← readAll term input))
  | "decode" =>
    let some t := decode (← readAll tree input) | throw "invalid STLC encoding"
    return showTerm t
  | "lean" => emit (← readAll term input) fuel
  | _ => throw "expected encode, decode or lean"

end AllYouNeedIsLean.Codec
