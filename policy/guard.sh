#!/usr/bin/env bash
# Execute the copy read from the trusted base, never the candidate's guard.
# 0 = unchanged, 3 = owner review required, other = comparison failed.
set -euo pipefail
base=$(git rev-parse --verify "$1^{commit}")
candidate=$(git rev-parse --verify "$2^{commit}")
protected=(
  CONSTITUTION.md AGENTS.md ROADMAP.md docs/adr docs/TCB.md
  policy Audit.lean Tests.lean test.sh examples
  .github .gitattributes flake.nix flake.lock lakefile.toml lake-manifest.json lean-toolchain
  AllYouNeedIsLean.lean AllYouNeedIsLean/Surface.lean
  AllYouNeedIsLean/{Lexer,Parser,Text,EndToEnd,Foundation,STLC,Evaluation,Core}.lean
)
if git diff --quiet --no-ext-diff --no-renames "$base" "$candidate" -- "${protected[@]}"; then
  exit 0
else
  result=$?
  if [ "$result" != 1 ]; then exit "$result"; fi
fi
git diff --name-status --no-renames "$base" "$candidate" -- "${protected[@]}"
echo 'Protected files changed. Explicit project owner review required.' >&2
exit 3
