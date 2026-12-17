# all-you-need-is-lean

Lean 4로 STLC + Bool 프로그램을 Universal Core v0 트리로 번역하고, 그 트리와 원본의 평가 결과가 일치함을 증명합니다. CLI는 Core에서 STLC를 복원하고, Lean이 다시 검사할 수 있는 프로그램과 증명을 생성합니다.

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

SHA-256 Git 저장소에서 Nix가 `unknown object format 'sha256'`을 보고하면 저장소 루트에서 `nix develop path:.`, `nix flake check path:.`를 사용하세요. 경로 입력은 Git 무시 파일도 스토어로 복사할 수 있으므로 개인 파일이 없는 깨끗한 체크아웃에서 사용하세요.

## 첫 번역

개발 셸에서 다음 예제를 실행합니다. [not.stlc](examples/not.stlc)는 `(λx : Bool. if x then false else true) false`입니다.

```sh
lake build stlc
cli=.lake/build/bin/stlc
"$cli" encode < examples/not.stlc > .lake/not.core
"$cli" decode < .lake/not.core
"$cli" lean < examples/not.stlc > .lake/Generated.lean
lake env lean .lake/Generated.lean
```

역변환은 `app lam bool if var 0 false true false`를 출력합니다. 마지막 명령은 생성된 증명을 검사하고 Core 프로그램을 실행해 `"true"`를 출력합니다.

입력은 공백으로 구분하는 전위 표기입니다. 괄호 없이 생성자마다 정해진 개수의 인자를 읽습니다. `var 0`은 가장 가까운 람다에 바인딩됩니다.

```text
Ty   ::= bool | arr Ty Ty
Term ::= true | false | var Nat | lam Ty Term | app Term Term | if Term Term Term
Tree ::= atom Nat | slot Nat | binder Tree Tree | pair Tree Tree | select Tree Tree Tree
```

- `encode`와 `decode`는 열린 항과 타입 오류가 있는 항도 구문 그대로 다룹니다. 복원 단위는 AST이며 공백과 원문 서식은 보존하지 않습니다.
- `binder`의 두 번째 자식에서 인덱스 범위가 확장됩니다. STLC 해석에서 원자 0과 1은 거짓과 참, 타입 위치의 2는 Bool입니다. `pair`는 타입 위치에서 화살표, 항 위치에서 적용입니다. 이 규약에 맞지 않는 트리는 디코더가 거부합니다.
- `lean`은 닫힌 유타입 항을 받습니다. 출력은 Lean의 귀납적 자료형으로 표현한 원본과 Core 트리, 결과값, 세 정리입니다. 실행 한도는 512회 전이입니다. 입력 오류나 한도 초과 시 오류를 표준 오류로 보내고 실패 상태로 종료합니다.

## v0.1 증명 범위

| 단계 | Lean으로 검증한 성질 |
|---|---|
| [M1](AllYouNeedIsLean/Foundation.lean) | 항과 관찰값에 대한 사상, 항등·합성 법칙, 보존 및 관찰 결과 집합 일치의 합성. 왕복 복원이 단사성을 함의하지만 Boolean 반전은 관찰값을 고정하면 의미 보존에 실패합니다. |
| [M2 구문과 타입](AllYouNeedIsLean/STLC.lean) | De Bruijn 인덱스, 포획을 피하는 동시 치환, 타입 검사 건전성·완전성, 왼쪽 우선 값 호출 소단계의 결정성과 타입 보존, 실행 함수와 전이 관계의 양방향 일치. |
| [M2 평가](AllYouNeedIsLean/Evaluation.lean) | 논리 관계로 닫힌 유타입 항의 값 도달과 진행을 증명합니다. Bool은 Lean의 Bool, 화살표는 함수로 해석하며 닫힌 Bool 항의 지시값은 소단계 결과와 정확히 일치합니다. |
| [M3–4](AllYouNeedIsLean/Core.lean) | 모든 STLC AST의 왕복, 디코딩에 성공한 트리의 역방향 복원, 타입·치환·단일 전이·다단계 계산의 보존과 반영. Core는 자체 전이 함수를 사용하며 추가 Bool 관찰 결과가 없습니다. |
| [M5–6](AllYouNeedIsLean/Backend.lean) | 동일한 전이 한도에서 두 실행 함수가 일치합니다. 생성된 파일에서 `typed`는 원본 타입, `recovered`는 복원, `verified`는 실제 Core 계산으로부터 원본과 대상의 값 도달을 증명합니다. |

## 자동 검사와 신뢰 경계

`nix flake check`는 별도 빌드 디렉터리에서 CLI와 검사를 실행합니다. 개발 셸에서는 `lake build stlc && lake env bash test.sh`로 반복할 수 있습니다.

- [Audit.lean](Audit.lean)은 라이브러리의 `AllYouNeedIsLean` 이름공간에서 공개 정리의 전이적 공리 의존성을 검사합니다. 허용 목록은 Lean 표준 공리 `propext`와 `Quot.sound`입니다. `sorryAx`, `Classical.choice` 등 그 밖의 공리가 발견되면 실패합니다. 검사 자체도 `sorry`와 임의 공리를 주입해 시험합니다.
- [Tests.lean](Tests.lean)은 항 생성자 1–5개, 변수 인덱스 0·1, 람다 인자 타입 Bool 또는 Bool → Bool인 AST 1,324개를 전수 검사합니다. 열린 항과 타입 오류도 포함합니다.
- 시드 `20261217`로 닫힌 Bool 항 10,000건을 생성해 텍스트 왕복, 타입, 단일 전이, 독립적인 지시값과 양쪽 실행 결과를 비교합니다. 첫 32건은 Lean 코드로 출력해 다시 검사하고 지시값과 대조합니다.
- [test.sh](test.sh)는 실제 CLI의 입출력, 오류 처리, 인덱스 변경·분기 반전·전이 예산 0으로 평가를 거부하는 변이의 검출을 확인합니다.

증명은 파싱된 AST에서 시작합니다. [텍스트 파서와 출력기](AllYouNeedIsLean/Codec.lean), 파일 입출력, Lean 컴파일러와 런타임의 정확성은 별도 증명이 없습니다. 생성된 정리는 파일에 적힌 원본 AST를 기준으로 합니다. 외부 입력 파일과의 일치는 테스트로 확인합니다. 커널과 허용한 공리, 빌드 도구도 신뢰 가정에 포함됩니다. 수학적 종료 정리는 실행 한도와 독립적이며, 큰 입력에는 자원 한계가 있습니다.

다음 과제는 텍스트 형식의 왕복 증명과 부트스트랩에 사용할 Lean 부분집합의 형식화입니다. 현재 단계에서는 자기 자신을 번역하지 않습니다.
