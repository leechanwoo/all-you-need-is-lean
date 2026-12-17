import AllYouNeedIsLean
open AllYouNeedIsLean Codec

def main (args : List String) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let result := match args with
    | ["lean"] => Total.compile input
    | ["lean", n] => do
      let limit ← number (bytes n)
      Total.compileWith (some limit) input
    | ["recover"] => match Reader.recover input with
      | some t => .ok (showTerm t)
      | none => .error "invalid generated file"
    | ["encode"] => translate "encode" input
    | ["decode"] => translate "decode" input
    | _ => .error "usage: stlc (encode|decode|recover|lean [steps]) < input"
  match result with
  | .ok text => IO.println text; return 0
  | .error msg => IO.eprintln msg; return 1
