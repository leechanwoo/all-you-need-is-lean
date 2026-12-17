#!/usr/bin/env bash
# Exercise the actual Nix-built adapter with a recording frontend.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
tmp=$(cd "$tmp" && pwd -P)
repo="$tmp/checkout with spaces"
git init -q --object-format=sha256 "$repo"
cat > "$tmp/probe" <<'PROBE'
#!/usr/bin/env bash
set -euo pipefail
case "$1" in
  flake)
    if [[ "$3" = path:explicit ]]; then exit 17; fi
    dir=${3#path:}
    [[ "$4" == -L && "$PWD" == "$repo" && "$dir" != "$repo" ]]
    [[ $(cat "$dir/tracked file") == edited && ! -e "$dir/deleted" ]]
    [[ ! -e "$dir/.git" && ! -e "$dir/private" && ! -e "$dir/.lake" ]]
    printf '%s\n' "$dir" > "$repo/snapshot"
    ;;
  develop)
    if [[ "$PWD" != "$repo" ]]; then [[ "$2" == -c ]]; exit; fi
    [[ "$2" == path:* && "$3" == -c && "$4" == lake && "$5" == build ]]
    ;;
  *) exit 1 ;;
esac
PROBE
chmod +x "$tmp/probe"
adapter=$(nix build -f nix/compat.nix --argstr project "$repo" \
  --argstr upstream "$tmp/probe" --no-link --print-out-paths)
export repo
"$adapter" develop -c lake build
cd "$repo"
touch flake.nix deleted
echo staged > 'tracked file'
git add flake.nix deleted 'tracked file'
echo edited > 'tracked file'
mv deleted private
mkdir .lake
"$adapter" flake check -L
[[ ! -e $(cat snapshot) ]]
"$adapter" develop -c lake build
status=0
"$adapter" flake check path:explicit || status=$?
[[ "$status" == 17 ]]
echo 'SHA-256 working tree, cleanup, argument and exit status checks passed'
