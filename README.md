# all-you-need-is-lean

프로그래밍 언어와 증명 언어 사이에서 번역이 보존하는 성질을 Lean 4로 검증하는 프로젝트입니다.

## 시작하기

Flakes를 사용할 수 있는 Nix 환경에서 저장소 루트를 엽니다. Apple Silicon macOS와 x86_64 및 ARM64 Linux를 대상으로 합니다.

```sh
nix develop
lake build
code .
```

셸에 들어가지 않고 편집기나 빌드 검사를 각각 실행할 수도 있습니다.

```sh
nix run .#code -- .
nix flake check
```

## 도구와 격리 범위

- `flake.lock`이 고정한 nixpkgs에서 Lean 4, Lake, Git, 빌드 도구, VS Code와 Lean 확장을 가져옵니다. 최초 실행에는 다운로드가 필요합니다.
- 개발 셸은 Nix 패키지만 PATH에 넣습니다. 시스템의 VS Code, Elan, Xcode 명령줄 도구를 별도로 설치할 필요가 없습니다.
- 편집기는 프로젝트 전용 `.nix-vscode/`에 사용자 데이터와 홈을 분리합니다. 개인 VS Code 설정이나 확장, 홈의 Git 설정을 공유하지 않습니다. 이 디렉터리는 커밋하지 않습니다.
- Lean 버전을 변경할 때는 nixpkgs와 `lean-toolchain`을 함께 갱신합니다. `nix flake check`가 버전 일치 여부와 깨끗한 소스에서의 Lake 빌드를 검사합니다.

## 첫 번째 정리

[AllYouNeedIsLean.lean](AllYouNeedIsLean.lean)의 `encode_injective`는 모든 입력을 인코딩한 뒤 원래 값으로 복원할 수 있다면 서로 다른 입력의 인코딩 결과도 다르다는 것을 증명합니다.
