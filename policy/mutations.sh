# Compare candidates against externally fixed inputs, expected ASTs and
# observations. This also catches well-typed certificates for the wrong AST.
set -euo pipefail
work=$1
cli=.lake/build/bin/stlc
count=0
expect() {
  local status=$1 wanted=$2 got
  if [[ "$wanted" == INVALID ]]; then [[ "$status" != 0 ]]; return; fi
  [[ "$status" == 0 ]] || return 1
  got=$("$cli" recover < "$work/candidate") || return 1
  [[ "$got" == "$wanted" ]]
}
probe() {
  local label=$1 wanted=$2 status=0
  shift 2
  "$@" > "$work/candidate" || status=$?
  if expect "$status" "$wanted" 2>"$work/reason"; then
    echo "surviving mutation $label" >&2; exit 1
  fi
  count=$((count + 1))
  echo "rejected $count $label"
}
emit() { echo "$1" | "$cli" lean; }
emit true > "$work/candidate"
expect 0 true
expect 1 INVALID
probe always-fail true false
probe accept-invalid INVALID emit true
probe constant-true false emit true
probe negate true emit false

# The exact independent observation obligation must fail on both maps.
for body in '!b' 'true'; do
  cat > "$work/Alphabet.lean" <<LEAN
import Contracts
def observe (b : Bool) : Bool := $body
def original (b : Bool) : Bool := $body
example (b : Bool) : original b = observe b := rfl
LEAN
  lean "$work/Alphabet.lean" > "$work/log"
  echo 'example : observe false = false := by decide' >> "$work/Alphabet.lean"
  if lean "$work/Alphabet.lean" > "$work/log" 2>&1; then exit 1; fi
  grep -q 'error:' "$work/log"
  count=$((count + 1))
  echo "rejected $count observation $body"
done

probe changed-index 'lam bool lam bool var 0' emit 'lam bool lam bool var 1'
probe captured 'lam bool app lam bool lam bool var 1 var 0' emit 'lam bool lam bool var 0'
probe swapped 'if true true false' emit 'if true false true'
source=$(cat examples/not.stlc)
mutate() {
  sed "$1" "$work/Generated.lean" > "$work/changed"
  if cmp -s "$work/Generated.lean" "$work/changed"; then exit 1; fi
  probe "$2" "$source" cat "$work/changed"
}
mutate 's/(n := 2)/(n := 1)/' skipped-step
mutate '/^theorem typed/d' removed-type
probe only-result "$source" echo true
mutate 's/^def program/def (program/' malformed
mutate 's/sound rfl/sound True.intro/' wrong-proof
{ cat "$work/Generated.lean"; echo 'def injected : Bool := true'; } > "$work/extra"
lean "$work/extra" > "$work/log"
probe injection "$source" cat "$work/extra"
selective() { if [[ "$1" == false ]]; then return 1; fi; emit "$1"; }
selective true > "$work/candidate"
expect 0 true
probe partial-refusal false selective false
test "$count" = 16
