{
  description = "all-you-need-is-lean";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { nixpkgs, ... }:
    let
      inherit (nixpkgs) lib;
      # This VS Code package has no x86_64-darwin build.
      forSystems = lib.genAttrs [ "aarch64-darwin" "aarch64-linux" "x86_64-linux" ];
      environment = system:
        let
          pkgs = import nixpkgs {
            inherit system;
            config.allowUnfreePredicate = pkg: lib.getName pkg == "vscode";
          };
          editor = pkgs.vscode-with-extensions.override {
            vscodeExtensions = [ pkgs.vscode-extensions.leanprover.lean4 ];
          };
          tools = with pkgs; [
            lean4 git openssh nix bashInteractive coreutils findutils gnugrep gnused
            gawk gnutar gzip which diffutils gnumake stdenv.cc
          ];
          isolate = ''
            unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_CC LEAN_AR LAKE_HOME ELAN_TOOLCHAIN
            export SHELL=${pkgs.bashInteractive}/bin/bash
            export PATH=${lib.makeBinPath tools}
          '';
          code = pkgs.writeShellScriptBin "code" ''
            ${isolate}
            unset VSCODE_IPC_HOOK_CLI
            root="$(git rev-parse --show-toplevel 2>/dev/null || pwd)"
            # The Lean extension probes ~/.elan/bin even when elan is absent from PATH.
            export HOME="$root/.nix-vscode/home"
            export ELAN_HOME="$HOME/.elan"
            mkdir -p "$HOME"
            export PATH="$(dirname "$0"):$PATH"
            exec ${editor}/bin/code --user-data-dir "$root/.nix-vscode/data" "$@"
          '';
        in {
          inherit code;
          check = pkgs.runCommandCC "all-you-need-is-lean-check" {
            nativeBuildInputs = [ pkgs.lean4 pkgs.git pkgs.actionlint ];
            src = lib.fileset.toSource {
              root = ./.;
              fileset = lib.fileset.unions [
                ./lakefile.toml ./lake-manifest.json ./lean-toolchain ./AllYouNeedIsLean.lean ./AllYouNeedIsLean ./Audit.lean
                ./Main.lean ./Tests.lean ./test.sh ./examples ./policy ./.github/workflows
              ];
            };
          } ''
            cp -R "$src" project
            chmod -R u+w project
            cd project
            export HOME="$TMPDIR"
            test "$(cat lean-toolchain)" = "leanprover/lean4:v${pkgs.lean4.version}"
            actionlint .github/workflows/verify.yml
            lake build stlc Contracts
            lake env bash test.sh
            touch "$out"
          '';
          shell = pkgs.mkShell {
            packages = tools ++ [ code ];
            shellHook = ''
              ${isolate}
              export PATH=${code}/bin:$PATH
            '';
          };
        };
      envs = forSystems environment;
    in {
      devShells = forSystems (system: { default = envs.${system}.shell; });
      packages = forSystems (system: { code = envs.${system}.code; });
      checks = forSystems (system: { lean = envs.${system}.check; });
    };
}
