# Build with -f so the bootstrap never opens the SHA-256 repository via libgit2.
{ project, upstream }:
let
  lock = builtins.fromJSON (builtins.readFile ../flake.lock);
  source = builtins.fetchTree lock.nodes.nixpkgs.locked;
  pkgs = import source.outPath { };
  inherit (pkgs) lib;
in
pkgs.writeShellScript "nix-lean-sha256" ''
  set -euo pipefail
  upstream=${lib.escapeShellArg upstream}
  project=${lib.escapeShellArg project}
  if [[ "$PWD" != "$project" || ! -f flake.nix ]]; then
    exec "$upstream" "$@"
  fi

  # Pass other commands and explicit flake inputs through unchanged.
  original=("$@")
  case "''${1-} ''${2-} ''${3-}" in
    "flake check "*)
      for arg in "''${@:3}"; do
        case "$arg" in
          -L|--print-build-logs|--no-build|--show-trace|--keep-going|--all-systems) ;;
          *) exec "$upstream" "$@" ;;
        esac
      done
      shift 2
      cmd=(flake check)
      ;;
    "develop -c "*|"develop --command "*|"develop  ")
      shift
      cmd=(develop)
      ;;
    "run .#code "*)
      shift 2
      cmd=(run)
      ;;
    *) exec "$upstream" "$@" ;;
  esac

  git=${pkgs.git}/bin/git
  if [[ "$("$git" rev-parse --show-object-format)" != sha256 ]]; then
    exec "$upstream" "''${original[@]}"
  fi

  # Capture the working files, including unstaged edits. Never copy .git,
  # untracked files, editor profiles or the Lake build directory.
  bin=${pkgs.coreutils}/bin
  tmp=$("$bin/mktemp" -d)
  trap '"$bin/rm" -rf -- "$tmp"' EXIT
  "$git" ls-files --cached --deduplicate -z |
    while IFS= read -r -d "" file; do
      # A tracked directory could have been replaced by a symlink.
      parent=$file
      while [[ "$parent" == */* ]]; do
        parent=''${parent%/*}
        [[ ! -L "$parent" ]] || exit 1
      done
      if [[ -f "$file" || -L "$file" ]]; then
        "$bin/cp" --parents --no-dereference -- "$file" "$tmp/"
      fi
    done
  ref="path:$tmp"
  if [[ "''${cmd[0]}" == run ]]; then ref+='#code'; fi
  "$upstream" "''${cmd[@]}" "$ref" "$@"
''
