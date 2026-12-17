# all-you-need-is-lean

Lean 4로 STLC + Bool 프로그램을 Universal Core v0 트리로 번역하고, 그 트리와 원본의 평가 결과가 일치함을 증명합니다. CLI는 Core에서 STLC를 복원하고, Lean이 다시 검사할 수 있는 프로그램과 증명을 생성합니다.

[헌법](CONSTITUTION.md) · [작업 지침](AGENTS.md) · [로드맵](ROADMAP.md) · [신뢰 경계](docs/TCB.md) · [설계 결정](docs/adr/0001-bootstrap.md)

최종 목표는 특정 기초 체계에 종속되지 않는 자기 기술·자기 호스팅 가능한 범용 수학적 메타 언어입니다. Lean은 최초 부트스트랩 도구이고 STLC는 첫 검증 사례입니다.

## 시작하기

Flakes를 사용할 수 있는 Nix 환경에서 저장소 루트를 엽니다. Apple Silicon macOS와 x86_64 및 ARM64 Linux를 대상으로 합니다.

```sh
nix develop
lake build stlc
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

### SHA-256 저장소에서 최초 한 번 설치

Nix 2.35.6의 libgit2는 이 저장소를 읽는 단계에서 `unknown object format 'sha256'` 오류를 냅니다. [설치 스크립트](nix/install.sh)는 잠금 파일의 nixpkgs로 [호환 실행기](nix/compat.nix)를 빌드합니다. 기존 Nix보다 `~/.local/bin`이 PATH에서 앞에 있어야 합니다. 이미 `~/.local/bin/nix`가 있으면 설치를 중단합니다.

```sh
bash nix/install.sh
hash -r
nix flake check
nix develop -c lake build
```

- 실행기는 설치한 저장소 루트에서만 `nix flake check`, `nix develop`, `nix develop -c …`, `nix run .#code`를 처리합니다. 다른 위치와 명령은 기존 Nix에 전달합니다. 데몬과 Git 형식은 유지합니다.
- Git이 추적하는 현재 작업 파일을 임시 경로에 복사하여 flake 입력으로 사용합니다. 미커밋 수정이 반영되며 새 파일은 먼저 `git add`로 등록합니다. 개발 셸과 Lake는 원래 작업 디렉터리에서 실행됩니다. 이 방식은 Git 리비전 메타데이터를 제공하지 않으며 임시 입력에 대한 잠금 파일 변경은 원본에 기록되지 않습니다.
- `bash nix/test.sh`로 파일 선택과 인수 전달을 검사합니다. 저장소를 옮기거나 실행기를 갱신할 때는 `readlink ~/.local/bin/nix`가 이 프로젝트의 `-nix-lean-sha256` 링크인지 확인하고 해당 링크만 제거한 뒤 재설치합니다. 제거하면 기존 Nix가 다시 선택됩니다.

## 첫 번역

개발 셸에서 다음 예제를 실행합니다. [not.stlc](examples/not.stlc)는 `(λx : Bool. if x then false else true) false`입니다.

```sh
lake build stlc
cli=.lake/build/bin/stlc
"$cli" encode < examples/not.stlc > .lake/not.core
"$cli" decode < .lake/not.core
"$cli" lean < examples/not.stlc > .lake/Generated.lean
"$cli" recover < .lake/Generated.lean
lake env lean .lake/Generated.lean
```

역변환은 `app lam bool if var 0 false true false`를 출력합니다. 마지막 명령은 생성된 증명을 검사하고 Core 프로그램을 실행해 `"true"`를 출력합니다.

입력은 공백으로 구분하는 전위 표기입니다. 괄호 없이 생성자마다 정해진 개수의 인자를 읽습니다. `var 0`은 가장 가까운 람다에 바인딩됩니다.

```text
Ty   ::= bool | arr Ty Ty
Term ::= true | false | var Nat | lam Ty Term | app Term Term | if Term Term Term
Tree ::= atom Nat | slot Nat | binder Tree Tree | pair Tree Tree | select Tree Tree Tree
```

- 구분자는 ASCII 공백, 탭, CR, LF입니다. 자연수는 십진 숫자로 쓰며 숫자 사이에 밑줄 하나를 허용합니다. `var 00_1`은 `var 1`로 정규화됩니다. 빈 숫자, 부호, 연속 밑줄, 잘못된 키워드와 남는 토큰은 거부합니다.
- `encode`와 `decode`는 열린 항과 타입 오류가 있는 항도 구문 그대로 다룹니다. 복원 단위는 AST이며 공백과 원문 서식은 보존하지 않습니다.
- `binder`의 두 번째 자식에서 인덱스 범위가 확장됩니다. STLC 해석에서 원자 0과 1은 거짓과 참, 타입 위치의 2는 Bool입니다. `pair`는 타입 위치에서 화살표, 항 위치에서 적용입니다. 이 규약에 맞지 않는 트리는 디코더가 거부합니다.
- `lean`은 닫힌 유타입 항을 받습니다. 출력은 Lean의 귀납적 자료형으로 표현한 원본과 Core 트리, 결과값, 세 정리입니다. 기본 경로는 종료 증명에 따라 필요한 최소 전이 횟수를 계산합니다. `stlc lean 2048`처럼 지정하면 한도가 적용됩니다. 기존 라이브러리 함수 `Codec.translate`의 생략 인자는 512로 유지합니다. 파서의 재귀 한도는 이 값과 별개로 토큰 수에서 결정됩니다. 입력 오류나 한도 초과 시 오류를 표준 오류로 보내고 실패 상태로 종료합니다.
- `recover`는 현재 형식의 생성 파일에서 원본을 복원합니다. 파일 전체가 다시 생성한 텍스트와 일치해야 하며 마지막 개행 하나는 허용합니다. 원문 서식은 정규화합니다. 제한 모드 파일을 똑같이 재생성하려면 같은 한도를 사용합니다.

## 전체 번역 계약

[60개 명제별 근거와 의존 공리](policy/Obligations.md) · [출력과 관찰 범위](docs/adr/0002-total.md)

[VerifiedTranslation](AllYouNeedIsLean/Specification.lean)의 실제 인스턴스는 [Certificate.verified](AllYouNeedIsLean/Certificate.lean)입니다. [Policy.release](policy/Contracts.lean)가 이 계약과 오류 분류, 고정 Bool 대응, 문맥적 동치, 계산·치환·증거의 양방향 관계, 상수 시그니처의 만족 조건을 함께 검사합니다. 코드 생성의 대상은 독립적으로 명세한 Lean 부분 언어입니다. 실제 Lean 구현과 이 명세의 일치에 필요한 가정은 [TCB](docs/TCB.md)에 기록합니다.

## v0.1 증명 범위

| 단계 | Lean으로 검증한 성질 |
|---|---|
| [M1](AllYouNeedIsLean/Foundation.lean) | 항과 관찰값에 대한 사상, 항등·합성 법칙, 보존 및 관찰 결과 집합 일치의 합성. 왕복 복원이 단사성을 함의하지만 Boolean 반전은 관찰값을 고정하면 의미 보존에 실패합니다. |
| [M2 구문과 타입](AllYouNeedIsLean/STLC.lean) | De Bruijn 인덱스, 포획을 피하는 동시 치환, 타입 검사 건전성·완전성, 왼쪽 우선 값 호출 소단계의 결정성과 타입 보존, 실행 함수와 전이 관계의 양방향 일치. |
| [M2 평가](AllYouNeedIsLean/Evaluation.lean) | 논리 관계로 닫힌 유타입 항의 값 도달과 진행을 증명합니다. Bool은 Lean의 Bool, 화살표는 함수로 해석하며 닫힌 Bool 항의 지시값은 소단계 결과와 정확히 일치합니다. |
| [M3–4](AllYouNeedIsLean/Core.lean) | 모든 STLC AST의 왕복, 디코딩에 성공한 트리의 역방향 복원, 타입·치환·단일 전이·다단계 계산의 보존과 반영. Core는 자체 전이 함수를 사용하며 추가 Bool 관찰 결과가 없습니다. |
| [M5–6](AllYouNeedIsLean/Backend.lean) | 동일한 전이 한도에서 두 실행 함수가 일치합니다. 생성된 파일에서 `typed`는 원본 타입, `recovered`는 복원, `verified`는 실제 Core 계산으로부터 원본과 대상의 값 도달을 증명합니다. |
| [M7–9](AllYouNeedIsLean/Roundtrip.lean) | 기본 번역의 정의역과 실패 분류, 최소 비용, 생성 파일의 해석 유일성·증명 항 판단, 외부 원문과 생성 파일의 왕복. |
| [M10–11](AllYouNeedIsLean/Paths.lean) | 바인딩·자유변수·치환 법칙, 정확한 단계 수와 경로 대응, 닫힌 유타입 항의 무한 경로 배제. |
| [M12](AllYouNeedIsLean/Contexts.lean) | 모든 타입에서 독립 Core 해석과 일치하고 닫는 Bool 문맥에서 완전 추상성이 성립합니다. 구문 검사까지 허용할 때의 반례를 포함합니다. |
| [M13–15](AllYouNeedIsLean/Composition.lean) | 실제 파일 결과로의 번역 합성, 유도 트리 복원, 등식 만족 조건, 통합 계약. |

## 원문에서 출력까지

1. [Lexer](AllYouNeedIsLean/Lexer.lean)의 `Lex`와 `Digits`가 입력 문자열의 UTF-8 바이트에서 어휘와 수의 의미를 정의합니다. `lex_iff`, `number_iff`가 실행 함수와의 양방향 대응을 증명합니다.
2. [Parser](AllYouNeedIsLean/Parser.lean)의 `TyG`, `TermG`, `TreeG`는 입력·결과·미소비 접미부의 관계입니다. [Text](AllYouNeedIsLean/Text.lean)의 `Correct.read`는 정확히 입력 전체가 문법에 맞을 때 성공함을 보입니다. `Correct.unique`, `Correct.reject`, `Correct.trailing` 및 재귀 한도의 충분성을 검증합니다. 두 출력기의 AST 왕복과 정규화는 `read_term`, `read_tree`, `normalize_text`, `text_roundtrip`, `text_reverse`로 확인합니다.
3. [Surface](AllYouNeedIsLean/Surface.lean)는 출력기와 별도로 생성자, 선언, 증명 항, 표시 명령의 구체적인 문자열 문법과 해석을 정의합니다. [EndToEnd](AllYouNeedIsLean/EndToEnd.lean)의 `translate_correct`는 실제 [translate](AllYouNeedIsLean/Codec.lean)가 생성한 파일에 대해 원문 AST, 타입, 복원과 평가 명제, 표시값, 추가 관찰 부재를 연결합니다.
4. `success_iff`는 원문이 닫힌 유타입 항이며 주어진 전이 한도 안에 값에 도달할 때 정확히 성공함을 보입니다. `translate_total`은 모든 해당 항에 대해 어떤 한도 이상에서는 항상 성공하며 결과가 동일함을 증명합니다. `encode_iff`와 `decode_iff`는 두 구문 변환의 성공 조건도 따로 고정합니다.

## 자동 검사와 신뢰 경계

`nix flake check`는 별도 빌드 디렉터리에서 CLI와 검사를 실행합니다. 개발 셸에서는 `lake build stlc Contracts && lake env bash test.sh`로 반복할 수 있습니다.

- [Audit.lean](Audit.lean)은 라이브러리 및 [계약](policy/Contracts.lean) 모듈의 정리 의존성을 전이적으로 검사하고 [필수 정리](policy/required.txt)가 감사에서 빠지면 실패합니다. 허용 목록은 Lean 표준 공리 `propext`와 `Quot.sound`입니다. `sorryAx`, `Classical.choice` 등 그 밖의 공리가 발견되면 실패합니다. 검사 자체도 `sorry`와 임의 공리를 주입해 시험합니다.
- [Tests.lean](Tests.lean)은 항 생성자 1–5개, 변수 인덱스 0·1, 람다 인자 타입 Bool 또는 Bool → Bool인 AST 1,324개를 전수 검사합니다. 열린 항과 타입 오류도 포함합니다.
- 시드 `20261217`로 닫힌 Bool 항 10,000건을 생성해 텍스트 왕복, 타입, 단일 전이, 독립적인 지시값과 양쪽 실행 결과를 비교합니다. 첫 32건은 Lean 코드로 출력해 다시 검사하고 지시값과 대조합니다.
- [test.sh](test.sh)는 실제 CLI의 입출력, 오류 처리, 인덱스 변경·분기 반전·전이 예산 0으로 평가를 거부하는 변이의 검출을 확인합니다.
- [음성 검사](policy/negative.sh)는 정리 삭제·개명·약화, 양쪽 의미론의 상수화, 감사 누락을 주입합니다. 외부 입력 `true`를 원본과 대상에서 함께 `false`로 인쇄하면 그 파일 자체는 Lean 검사를 통과하지만 독립 출력 문법 증명이 실패하는 경우도 재현합니다.
- [CI](.github/workflows/verify.yml)는 신뢰하는 기준 커밋과 정책 변경을 비교합니다. 실제 관리자 승인 및 원격 브랜치 보호에는 [저장소 외부 절차](docs/TCB.md)가 필요합니다.
- [16개 변이](policy/mutations.sh)는 성공·거부, 관찰 대응, 바인딩, 분기, 단계 수, 선언·증명 항 훼손과 삽입을 시험합니다. 1032회 전이가 필요한 항은 512 한도에서 실패하고 기본 경로에서는 복원과 실제 Lean 검사까지 통과합니다.
- Apple Silicon macOS에서 `git diff --check`, `nix flake check -L`, `nix develop -c lake build`로 확인합니다. Linux 실행 여부는 별도 CI 결과로 판단합니다.

증명은 Lean `String`인 외부 입력에서 시작해 자체 정의한 구체적 출력 문법과 해석까지 이어집니다. 실제 Lean 파서·elaborator·커널 전체, 터미널 I/O, 네이티브 코드 생성 및 자원 제한은 [남은 신뢰 경계](docs/TCB.md)입니다. 생성 파일 재검사는 이 경계에 대한 회귀 시험입니다. 자기 호스팅은 [후속 단계](ROADMAP.md)에 있습니다.
