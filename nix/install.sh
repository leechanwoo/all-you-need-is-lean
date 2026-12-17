#!/usr/bin/env bash
# Install a GC-rooted executable without changing the daemon or shell startup.
set -euo pipefail
cd "$(dirname "$0")/.."
project=$(pwd -P)
target="$HOME/.local/bin/nix"
if [[ -e "$target" || -L "$target" ]]; then
  echo "Refusing to overwrite $target" >&2
  exit 1
fi
upstream=$(type -P nix)
[[ "$upstream" = /* ]] || exit 1
mkdir -p "$HOME/.local/bin"
"$upstream" build -f nix/compat.nix --argstr project "$project" \
  --argstr upstream "$upstream" --out-link "$target"
echo "Installed $target for $project"
