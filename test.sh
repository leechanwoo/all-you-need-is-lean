# Run with: lake build stlc Contracts && lake env bash test.sh
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cli=.lake/build/bin/stlc

lean Audit.lean | tee "$work/audit"
{
  echo AllYouNeedIsLean
  find AllYouNeedIsLean policy -name "*.lean" -print | sed -e "s@^policy/@@" -e "s@/@.@g" -e "s/\\.lean$//"
} | sort > "$work/expected"
sed -n "s/^AUDIT_MODULE //p" "$work/audit" | sort > "$work/actual"
diff -u "$work/expected" "$work/actual"
bash policy/negative.sh "$work"
bash policy/test-guard.sh "$work"
for kind in sorryAx forbidden; do
  {
    head -n 2 Audit.lean
    if [ "$kind" = sorryAx ]; then
      echo 'theorem AllYouNeedIsLean.bad : False := by sorry'
    else
      echo 'axiom forbidden : False'
      echo 'theorem AllYouNeedIsLean.bad : False := forbidden'
    fi
    tail -n +3 Audit.lean
  } > "$work/Negative.lean"
  if lean "$work/Negative.lean" > "$work/log" 2>&1; then
    echo "audit accepted $kind" >&2
    exit 1
  fi
  grep -qF "depends on unapproved axiom $kind" "$work/log"
  echo "audit rejected $kind"
done

printf '\t var  00_1\r\n' | "$cli" encode | "$cli" decode | grep -Fx 'var 1'
for invalid in 'var 1__2' 'var _1' 'var 2_' 'var -1' 'var １２' 'false true' ''; do
  if echo "$invalid" | "$cli" encode > "$work/invalid" 2>&1; then exit 1; fi
done
if "$cli" lean 1 < examples/not.stlc > "$work/invalid" 2>&1; then exit 1; fi
grep -qF 'budget exhausted' "$work/invalid"
"$cli" lean 2 < examples/not.stlc > "$work/Small.lean"
lean "$work/Small.lean" | grep -Fx '"true"'
"$cli" encode < examples/not.stlc | "$cli" decode > "$work/back.stlc"
diff "$work/back.stlc" examples/not.stlc
if echo 'app true false' | "$cli" lean > "$work/invalid" 2>&1; then exit 1; fi
grep -qF 'ill-typed' "$work/invalid"
"$cli" lean < examples/not.stlc > "$work/Generated.lean"
lean "$work/Generated.lean" > "$work/result"
grep -Fx '"true"' "$work/result"

# Keep the source and expected result fixed. The final mutation refuses all steps.
for mutation in '/^def program/s/slot 0/slot 1/' \
                '/^def program/s/(.atom 0) (.atom 1)/(.atom 1) (.atom 0)/' \
                's/(n := 512)/(n := 0)/'; do
  sed "$mutation" "$work/Generated.lean" > "$work/Mutant.lean"
  if lean "$work/Mutant.lean" > "$work/log" 2>&1; then
    echo "surviving mutation: $mutation" >&2
    exit 1
  fi
  grep -q 'error:' "$work/log"
  echo "rejected: $mutation"
done
lean --run Tests.lean > "$work/Samples.lean"
lean "$work/Samples.lean" > "$work/results"
test "$(wc -l < "$work/results")" -eq 32
