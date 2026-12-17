# 로드맵

[헌법](CONSTITUTION.md)이 목적과 불변량을 정한다. 아래 순서는 검증 가능한 다음 단계의 제안이며, 특정 구현 언어를 영구적으로 고정하지 않는다. 각 단계는 앞선 정리와 반례를 유지하고 새 가정을 [신뢰 경계](docs/TCB.md)에 기록한 뒤 완료한다.

## v0.1 · STLC + Bool 첫 사례

[60개 의무별 증명과 공리](policy/Obligations.md) · [전체 계약](policy/Contracts.lean) · [설계 결정](docs/adr/0002-total.md)

### Lean이 확인하는 명제

| 단계 | 확인한 성질 | 근거 |
|---|---|---|
| M1 | 관찰값을 매핑하는 번역의 항등·합성 법칙, 의미 보존과 결과 집합 일치의 합성. 왕복에 성공하는 Boolean 반전이 의미 보존에는 실패한다. | [Foundation](AllYouNeedIsLean/Foundation.lean) |
| M2 | De Bruijn 치환, 타입 검사 건전성·완전성, 진행·타입 보존·결정성, 닫힌 유타입 항의 값 도달. 닫힌 Bool의 소단계 결과가 함수와 Bool로 해석한 지시값과 일치한다. | [STLC](AllYouNeedIsLean/STLC.lean), [Evaluation](AllYouNeedIsLean/Evaluation.lean) |
| M3–4 | 모든 AST의 왕복 및 단사성, 디코딩 가능한 트리의 복원, 타입·치환·계산의 보존과 반영, 추가 관찰 배제. | [Core](AllYouNeedIsLean/Core.lean), [Backend](AllYouNeedIsLean/Backend.lean) |
| M5–6 입력 | UTF-8 바이트 위에서 어휘, 십진수와 접두 문법을 정의한다. 구현과 문법의 양방향 일치, 정확한 잔여 토큰, 재귀 한도 충분성, 전부 소비, 모호성 배제, 정규 출력과 역번역의 왕복을 증명한다. | [Lexer](AllYouNeedIsLean/Lexer.lean), [Parser](AllYouNeedIsLean/Parser.lean), [Text](AllYouNeedIsLean/Text.lean) |
| M5–6 출력 | 외부 문자열에서 출발한 실제 번역 성공 조건, 지원 입력에 충분한 연료의 존재, 구체적인 Lean 출력 문법의 유도와 세 증명 명제, 실행 결과의 일치. | [Surface](AllYouNeedIsLean/Surface.lean), [EndToEnd](AllYouNeedIsLean/EndToEnd.lean) |
| M7 | 외부 원문에서 기본 경로의 성공과 실패, 최소 비용과 제한 경로의 일치, 오류 분류 | [Total](AllYouNeedIsLean/Total.lean) |
| M8–9 | 고정된 Lean 부분 언어의 증명 항 타입 규칙·정상형·명령 경계, 출력 해석 유일성과 실제 복원 | [Certificate](AllYouNeedIsLean/Certificate.lean), [Boundary](AllYouNeedIsLean/Boundary.lean), [Reader](AllYouNeedIsLean/Reader.lean), [Roundtrip](AllYouNeedIsLean/Roundtrip.lean) |
| M10–11 | 자유변수와 치환, 재색인, 유한·무한 경로 및 단계 수 대응 | [Binding](AllYouNeedIsLean/Binding.lean), [Paths](AllYouNeedIsLean/Paths.lean), [Coverage](AllYouNeedIsLean/Coverage.lean) |
| M12 | 열린 항의 지시값과 대입, 독립 트리 해석, 유한 정의 가능성과 닫는 Bool 문맥에서의 완전 추상성 | [Meaning](AllYouNeedIsLean/Meaning.lean), [Finite](AllYouNeedIsLean/Finite.lean), [Contexts](AllYouNeedIsLean/Contexts.lean) |
| M13–15 | 파일까지의 합성, 유도 트리 규칙과 왕복, 상수 재색인의 만족 조건, 통합 증명과 감사 | [Composition](AllYouNeedIsLean/Composition.lean), [Evidence](AllYouNeedIsLean/Evidence.lean), [TreeRules](AllYouNeedIsLean/TreeRules.lean), [Audit](Audit.lean) |

### 실행 검사

[회귀 검사](test.sh)는 CLI 및 실제 Lean 재검사, [유한·생성 표본](Tests.lean), 음성 검사와 정책 변경 감지를 포함한다. [검증 계약](policy/Contracts.lean)과 [감사](Audit.lean)는 실행 테스트와 별도로 빌드한다. 표본 결과를 다른 모든 입력에 대한 보장으로 확대하지 않는다.

2026-12-18 Apple Silicon macOS에서 Nix flake 검사와 개발 셸 Lake 빌드가 통과했다. 60행·217개 필수 이름, 보조 정리 포함 1068개 정리를 감사했다. 1324개 전수 사례와 고정 시드 1만 건, 32개 표본의 Lean 재검사, 1032단계 예제, 16개 변이 및 감사 누락·공리 주입 검사를 실행했다. Linux 및 GitHub 원격 실행은 이 기록에 포함하지 않는다.

### 미완료

Lean 자체의 토크나이저·파서·elaborator가 모든 생성 파일을 정확히 같은 의미로 처리한다는 정리는 없다. 출력은 STLC와 Core의 deep embedding이다. 임의 Lean 소스 입력, 효과·발산, 증명 언어 간 증명 객체 번역, 임의의 대상 문맥에서의 완전 추상성 및 자기 호스팅은 지원하지 않는다.

## 이후의 완료 기준

| 단계 | 진입 질문 | 완료 기준 |
|---|---|---|
| 1. 텍스트 경계 확장 | 독립 출력 문법과 실제 수신기가 일치하는가? | 현재 부분 언어와 파일 복원에서 더 나아가 수신기 자체의 파싱·이름 해석·타입 검사 구현과의 대응을 증명한다. 남는 Lean 및 I/O 가정을 분리한다. |
| 2. 일반화한 언어 정의 | 두 번째 언어를 추가할 때 무엇이 공통인가? | 두 언어의 서명·바인더·판단·규칙을 데이터로 정의하고, 유도한 STLC 모델과 기존 모델의 양방향 대응을 증명한다. |
| 3. GAT·CwF·논리 프레임워크 | 의존적 문맥과 치환을 합성할 수 있는가? | 일반화 대수 이론으로 한 의존 타입 단편을 기술하고 CwF 해석에서 문맥 확장·항등·치환 합성·타입 안정성을 증명한다. 실행 가능한 최소 검사 규칙을 공개한다. |
| 4. 이론 사상 | 어느 변환을 안전하게 이어 붙일 수 있는가? | 서명·유도·모델에 대한 사상과 정의역을 명시하고 항등·합성, 무손실 예와 비가역 정제 예를 각각 증명한다. |
| 5. 복수 논리 | 서로 다른 논리에서 진리와 증거를 어떻게 옮기는가? | 두 논리를 독립적으로 명세하고 Institution의 만족 조건과 지원 단편의 증명 객체 대응을 검증한다. 고차 경로가 구별되는 경우 보존 증거나 명시적인 제한을 둔다. |
| 6. Lean 부분집합 | 부트스트랩 코드의 어떤 기능을 수용해야 하는가? | 실행 코어가 쓰는 귀납형·재귀·유니버스 등 지원 목록을 확정하고 구문·타입·계산의 대응 및 미지원 입력 거부를 검증한다. |
| 7. 자기 기술 | 메타 언어가 자체 문법과 규칙을 표현하는가? | 자체 서명·판단·검사기의 표현을 생성하고 원래 외부 모델과의 대응 및 복원을 증명한다. 자기 일관성을 가정하지 않는다. |
| 8. 자기 호스팅 | 번역기로 번역기 자체를 만들 수 있는가? | 최초 구현과 자체 구현의 실행 관계를 증명하고 두 세대의 재빌드를 재현한다. 고정점 검사와 의미 정리를 별도 제공한다. |
| 9. 독립 교차 검증 | 공통 실패 원인을 줄였는가? | 독립적으로 구현한 두 검사기에서 같은 핵심 증거와 부정 사례를 검증하고 공통 TCB와 남은 비대칭을 공개한다. |

고차 범주론·HoTT는 경로나 증명 사이의 일관성이 실제 의무가 되는 단계에서 검토한다. 모든 언어 쌍에 네이티브 전단사 번역이 존재한다고 전제하지 않는다.
