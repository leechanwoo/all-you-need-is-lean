# Deliberately compile invalid candidates outside the working tree.
# The mutated implementation must first compile on its own.
set -euo pipefail
work=$1
core=AllYouNeedIsLean/Core.lean
for test in deleted renamed weakened True False; do
  case "$test" in
    deleted|weakened)
      sed '/^theorem exact_results/,$d' "$core" > "$work/Candidate.lean"
      if [ "$test" = weakened ]; then
        echo 'theorem exact_results : True := True.intro' >> "$work/Candidate.lean"
      fi
      echo 'end AllYouNeedIsLean.Core' >> "$work/Candidate.lean"
      ;;
    renamed)
      sed 's/^theorem exact_results /theorem renamed /' "$core" > "$work/Candidate.lean"
      ;;
    True|False)
      sed '/^def evalS /,$d' "$core" > "$work/Candidate.lean"
      cat >> "$work/Candidate.lean" <<LEAN
def evalS : Semantics source := fun _ _ => $test
def evalT : Semantics target := fun _ _ => $test
theorem exact_results : Equivalence evalS evalT translation := by
  intro t b
  change $test ↔ ∃ c : Bool, $test ∧ c = b
  constructor
  · exact fun h => ⟨b, h, rfl⟩
  · exact fun h => h.elim (fun _ e => e.1)
end AllYouNeedIsLean.Core
LEAN
      ;;
  esac
  lean "$work/Candidate.lean"
  tail -n +2 policy/Contracts/CoreLaws.lean >> "$work/Candidate.lean"
  if lean "$work/Candidate.lean" > "$work/log" 2>&1; then
    echo "contract accepted $test" >&2
    exit 1
  fi
  grep -q 'error' "$work/log"
  echo "contract rejected: $test"
done

# Deliberately omit a protected name from the actual audited set.
sed '/audited := audited.insert/i\
    if name == `AllYouNeedIsLean.Core.roundtrip then continue
' Audit.lean > "$work/Omitted.lean"
if lean "$work/Omitted.lean" > "$work/log" 2>&1; then exit 1; fi
grep -q 'missing audit target: AllYouNeedIsLean.Core.roundtrip' "$work/log"
echo 'audit rejected: omitted theorem'

# A coordinated printer error can produce a perfectly checkable certificate
# for the wrong external input. Test the two independent checks separately.
sed -e 's/=> s!"(.lit {b})"/=> s!"(.lit {(!b)})"/' \
    -e 's/=> s!"(.atom {i})"/=> s!"(.atom {if i == 0 then 1 else if i == 1 then 0 else i})"/' \
    AllYouNeedIsLean/Codec.lean > "$work/Printer.lean"
cat >> "$work/Printer.lean" <<'LEAN'
def main : IO Unit := do
  let .ok text := AllYouNeedIsLean.Codec.translate "lean" "true"
    | throw (IO.userError "expected output")
  IO.println text
LEAN
lean --run "$work/Printer.lean" > "$work/Wrong.lean"
lean "$work/Wrong.lean" | grep -Fx '"false"'
tail -n +2 AllYouNeedIsLean/Surface.lean >> "$work/Printer.lean"
if lean "$work/Printer.lean" > "$work/log" 2>&1; then exit 1; fi
grep -q 'TermForm' "$work/log"
grep -q 'TreeForm' "$work/log"
echo 'surface proofs rejected coordinated source and target corruption'

# The policy must still fail if the proof exists but a numbered row vanishes.
sed '/^| 37 |/d' policy/Obligations.md > "$work/Missing.md"
sed "s@policy/Obligations.md@$work/Missing.md@" Audit.lean > "$work/Missing.lean"
if lean "$work/Missing.lean" > "$work/log" 2>&1; then exit 1; fi
grep -q 'missing obligation 37' "$work/log"
echo 'audit rejected: omitted obligation 37'
