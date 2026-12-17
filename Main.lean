import AllYouNeedIsLean
open AllYouNeedIsLean.Codec

def main (args : List String) : IO UInt32 := do
  let (cmd, fuel) ← match args with
    | [cmd] => pure (cmd, 512)
    | ["lean", n] => do
      let .ok limit := number (bytes n) | throw (IO.userError "expected a natural step limit")
      pure ("lean", limit)
    | _ => throw (IO.userError "usage: stlc (encode|decode|lean [steps]) < input")
  let input ← (← IO.getStdin).readToEnd
  match translate cmd input fuel with
  | .ok text => IO.println text; return 0
  | .error msg => IO.eprintln msg; return 1
