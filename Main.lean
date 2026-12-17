import AllYouNeedIsLean

def main (args : List String) : IO UInt32 := do
  let [cmd] := args | IO.eprintln "usage: stlc (encode|decode|lean) < input"; return 2
  let input ← (← IO.getStdin).readToEnd
  match AllYouNeedIsLean.Codec.translate cmd input with
  | .ok text => IO.println text; return 0
  | .error msg => IO.eprintln msg; return 1
