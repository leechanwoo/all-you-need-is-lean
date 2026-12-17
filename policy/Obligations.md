# STLC + Bool 검증 명제

[최상위 계약](Contracts.lean)의 Policy.release와 [실행 경로](../AllYouNeedIsLean/Certificate.lean)의 Certificate.verified는 모두 PQ이다. 아래 각 정리의 공리 의존은 P가 propext, Q가 Quot.sound, -가 없음이다. [Audit](../Audit.lean)이 각 행의 번호, 필수 이름 등록, 정리 여부 및 실제 전이적 의존을 대조한다. 결과가 다르면 빌드가 실패한다. 전체 이름에는 AllYouNeedIsLean 접두사를 붙인다.

1–8은 외부 STLC 문자열과 닫힌 유타입 항에 대한 기본 경로를 다룬다. 9–20은 [출력 부분 언어](../docs/TCB.md) 안의 판단이다. 21–28은 공백과 숫자 표기를 버리는 AST 복원이다. 29–60에서 원본은 De Bruijn STLC, 대상은 대응 Core v0 프로파일이다. 관찰은 닫는 대입과 Bool 문맥으로 한정한다. 표의 명제와 실제 Lean 구현 사이의 경계는 [설계 결정](../docs/adr/0002-total.md)에 따른다.

| 번호 | 명제 및 전제 | 근거 정리/공리 |
|---|---|---|
| 1 | 닫힌 유타입 항의 접근 가능성과 무제한 비용 계산 종료 | Total.accessible/PQ Total.cost_exact/PQ |
| 2 | 유효 원문에서 기본 번역 성공 및 결과 존재 | Total.compile_valid/PQ Total.total_iff/PQ |
| 3 | 기본 번역 실패와 무효 입력의 동치 | Total.failure_iff/PQ |
| 4 | 최소 비용 이상에서 제한 CLI와 기존 함수의 결과 일치 | Total.limited_agrees/PQ |
| 5 | 성공 뒤 한도 증가 시 원본·타입·결과 유지 | Laws.bounded_success/PQ Total.more_fuel/PQ |
| 6 | 모든 항과 한도에서 내부 불일치 오류 불가 | Total.no_disagreement/PQ |
| 7 | 구문·열린 항·타입·연료 오류와 우선순위, 별도 구문 모드 | Total.error_iff/PQ Laws.scope/PQ encode_iff/PQ decode_iff/PQ |
| 8 | 최소 비용과 도달 값의 존재 및 유일성 | Laws.minimal/PQ Exact.bound/PQ least_unique/PQ |
| 9 | 실제 성공 문자열에 독립 파일 문법 적용 | Total.compile_correct/PQ Certificate.accepted/PQ Certificate.checked_bounded/PQ |
| 10 | 동일 파일의 다섯 필드 해석 유일 | Reader.unique/PQ |
| 11 | 생성자 경계·괄호·십진 숫자와 잔여 토큰 | Reader.digits_safe/PQ Reader.number_words/PQ Reader.type_tokens/PQ Reader.term_tokens/PQ Reader.tree_tokens/PQ Certificate.numeric/P |
| 12 | 고정 환경의 이름 해석 및 지역 참조 | imports_fixed/- Certificate.scope_ok/P |
| 13 | 세 정의 본문에 타입이 붙은 생성자 유도 | Surface.term_form/PQ Surface.tree_form/PQ Surface.type_form/P Reader.file_fields/PQ Certificate.checked_file/PQ |
| 14 | 세 정리의 명제 형성, HasType의 인덱스는 Prop | Certificate.elaborate/PQ Certificate.accepted/PQ |
| 15 | sound·rfl·certify 적용의 특수화된 타입 규칙 | Certificate.elaborate/PQ Certificate.accepted/PQ |
| 16 | 네 rfl 위치의 닫힌 생성자 환산 및 공통 정상형 | Certificate.reify_nf/PQ Certificate.execute_nf/P Certificate.conversion/PQ Certificate.accepted/PQ Certificate.common_nf/P Certificate.execute_within/PQ |
| 17 | 표시 명령의 String 결과와 정규 결과값 일치 | Certificate.accepted/PQ |
| 18 | 지역 환경의 중복·선행 의존·표시 순서 검사 | Certificate.scope_ok/P Certificate.accepted/PQ |
| 19 | 정해진 명령열과 안전한 숫자만 생성, 복원기 재검사 | Surface.file_form/PQ Reader.digits_safe/PQ Laws.reader_sound/PQ Certificate.no_insertion/PQ Certificate.term_safe/PQ Certificate.tree_safe/PQ Certificate.type_safe/PQ |
| 20 | 파일만으로 원본·트리·값·타입·한도 추출 | Reader.file_fields/PQ Reader.unique/PQ |
| 21 | 실제 역함수의 성공과 수용 범위 | Reader.read_render/PQ Laws.reader_sound/PQ |
| 22 | 원문에서 AST와 정규 표기를 복원, CLI 마지막 LF 허용 | Laws.output_read/PQ |
| 23 | 기본 생성상에서 재생성, 제한 모드는 같은 한도 | Reader.inverse/PQ Laws.bounded_reverse/PQ |
| 24 | 같은 기본 출력이면 원문 AST 동일 | Laws.output_injective/PQ |
| 25 | 유효 텍스트 정규화 멱등 | Codec.normalize_text/PQ |
| 26 | 유효 원문 정규형 일치와 AST 일치 동치 | Reader.normal_iff/PQ |
| 27 | 타입 검사 통과한 임의 트리의 유일한 유타입 원상 | Laws.image/PQ |
| 28 | De Bruijn 항 전체와 슬롯별 자유 참조 복원 | Laws.output_read/PQ Laws.slots/P |
| 29 | 자유변수 집합 양방향 일치 | Laws.slots/P |
| 30 | 닫힘 및 그 부정의 대응 | Laws.closed_iff/PQ Laws.scope/PQ |
| 31 | 디코딩 가능한 전체 상에서 재명명과 그 역해석 | Laws.natural/PQ Laws.rename_back/PQ |
| 32 | 치환 후 자유변수의 정확한 상, 바인더 포획 배제 | Laws.shift/PQ Laws.capture/PQ |
| 33 | 사용하지 않는 인덱스 변경 불변 | Laws.support/- Laws.unused/PQ |
| 34 | 사용 변수의 타입을 지키는 약화·축소 | Laws.reindex/PQ Core.rename_encode/P |
| 35 | 유타입 동시 치환 항등·합성·결합 | Laws.sub_identity/PQ Laws.compose/PQ Laws.context_laws/PQ STLC.sub_sub/PQ |
| 36 | 인코딩의 치환 및 재색인 합성 보존 | Laws.compose/PQ Laws.index_comp/PQ |
| 37 | 유한 경로 및 무한 상태열의 전단사, 타입 가정 없음 | Laws.paths/PQ Laws.path_inj/PQ Laws.streams/PQ |
| 38 | 정확히 n번의 전이 양방향 대응 | Laws.count_iff/PQ |
| 39 | 값 여부와 전이 불가능 여부의 독립 대응 | Laws.terminal/PQ |
| 40 | 닫힌 유타입 트리에서 모든 도달 상태의 타입 및 진행 | Laws.safe/PQ |
| 41 | 닫힌 유타입 양쪽의 무한 CBV 경로 부재 | Laws.no_infinite/PQ Laws.core_finite/PQ |
| 42 | 한 단계 강한 쌍방 모사 및 대상의 추가 전이 배제 | Laws.bisim/PQ Core.step_iff/PQ |
| 43 | 열린 항의 지시값은 타입에 맞는 자유변수에만 의존 | Laws.local_env/PQ |
| 44 | 동시 치환과 환경 해석 일치 | Laws.den_sub/PQ Laws.plug_den/PQ |
| 45 | 유타입 전이마다 모든 환경에서 지시값 유지 | Laws.den_step/PQ |
| 46 | 독립 트리 해석과 모든 원본 타입에서 일치 | Laws.agreement/PQ |
| 47 | 문맥 삽입·닫는 치환과 번역의 교환 | Core.beta_encode/PQ Core.replace_encode/PQ Laws.plug_tree/PQ |
| 48 | 닫는 Bool 관찰 문맥 동치 보존 | Laws.contextual_iff/PQ Laws.closing_iff/PQ Laws.all_contexts/PQ |
| 49 | 해당 Core 문맥 동치 반영 | Laws.contextual_iff/PQ Laws.image/PQ Laws.all_contexts/PQ |
| 50 | 모든 타입의 유한 정의 가능성·구별 검사·완전 추상성, 구문 관찰 반례 | Laws.cover/PQ Laws.definable/PQ Laws.realize/PQ Laws.full/PQ Laws.syntax_counterexample/PQ Laws.full_core/PQ |
| 51 | 단사 관찰의 반영, 실제 Bool 대응 고정 | Laws.reflect_obs/- Laws.bool_fixed/- Policy.release/PQ |
| 52 | 양방향 왕복의 합성 | Laws.iso_comp/P |
| 53 | 부분 함수 합성 성공과 실패의 정확한 조건 | Laws.partial_comp/PQ |
| 54 | 실제 기본 번역과 두 추상 사상의 합성, 파일의 결과 관찰 | Laws.stage1/PQ Laws.stage2/PQ Laws.pipeline/PQ |
| 55 | 문맥·타입별 구문 동형 및 바인딩 연산 대응 | Laws.typed_iso/PQ Core.rename_encode/P Core.replace_encode/PQ |
| 56 | 재색인의 자연성 및 환경 의미 | Laws.index_comp/PQ Laws.natural/PQ Laws.den_ren/PQ |
| 57 | 타입 판단에서 명시 증거 존재, Core 규칙으로 변환 | Laws.evidence_type/P Laws.rules_forward/PQ Laws.preserve_rules/PQ |
| 58 | 계산 및 값 전제의 규칙별 변환 | Laws.evidence_step/P Laws.evidence_val/P Laws.rules_forward/PQ |
| 59 | Type의 유도 트리와 규칙·전제 순서 양방향 복원 | Laws.derive/P Laws.proof_inverse/PQ Laws.rules_reverse/PQ Laws.rule_roundtrip/PQ Laws.derive_iff/PQ |
| 60 | 유한 상수 문맥·타입 보존 사상과 등식 문장 만족 조건 | Laws.satisfaction/PQ |
