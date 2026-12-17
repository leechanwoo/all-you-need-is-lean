import AllYouNeedIsLean.Surface

namespace AllYouNeedIsLean
open STLC Core Codec Surface

/-- A value reached after at most n call-by-value transitions. -/
inductive Within : Nat → Term → Term → Prop where
  | stop : Value v → Within n v v
  | step : Step t u → Within n u v → Within (n+1) t v

theorem run_value (h : Value v) (n : Nat) : runSource n v = some v := by
  cases n <;> cases h <;> rfl

theorem within_iff : Within n t v ↔ runSource n t = some v := by
  constructor
  · intro h
    induction h with
    | stop hv => exact run_value hv _
    | step s _ ih => rw [runSource, step_exec s]; exact ih
  · induction n generalizing t with
    | zero =>
      rw [runSource]
      split
      · intro e; cases e; exact .stop (of_isVal (by assumption))
      · intro e; contradiction
    | succ n ih =>
      rw [runSource]
      cases e : step? t with
      | some u => exact fun h => .step (step_sound e) (ih h)
      | none =>
        simp only
        split
        · intro h; cases h; exact .stop (of_isVal (by assumption))
        · intro h; contradiction

theorem enough (s : Steps t v) (hv : Value v) : ∃ k, ∀ n ≥ k, Within n t v := by
  induction s with
  | refl => exact ⟨0, fun _ _ => .stop hv⟩
  | more step _ ih =>
    obtain ⟨k, h⟩ := ih hv
    refine ⟨k+1, ?_⟩
    intro n hn
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ n => exact .step step (h n (Nat.le_of_succ_le_succ hn))

theorem run_both (h : Within n t v) : runCore n (encode t) = some (encode v) := by
  rw [run_correspondence, within_iff.mp h]; rfl

theorem emit_ok (ht : Typed [] t A) (hv : Within n t v) :
    emit t n = .ok (render t (encode t) v A n) := by
  unfold emit
  rw [complete ht]
  simp [within_iff.mp hv, run_both hv]
  rfl

theorem emit_iff : emit t n = .ok out ↔
    ∃ A v, Typed [] t A ∧ Within n t v ∧ out = render t (encode t) v A n := by
  constructor
  · intro e
    cases ht : inferTy [] t with
    | none => simp [emit, ht] at e
    | some A =>
      cases hv : runSource n t with
      | none => simp [emit, ht, hv] at e
      | some v =>
        have h := within_iff.mpr hv
        rw [emit_ok (sound ht) h] at e
        exact ⟨_, _, sound ht, h, (Except.ok.inj e).symm⟩
  · rintro ⟨_, _, ht, hv, rfl⟩
    exact emit_ok ht hv

theorem translate_iff : translate "lean" input n = .ok out ↔
    ∃ t A v, Text TermG input t ∧ Typed [] t A ∧ Within n t v ∧
      out = render t (encode t) v A n := by
  constructor
  · intro e
    cases ht : readAll term input with
    | error => simp [translate, ht, bind, Except.bind] at e
    | ok t =>
      simp only [translate, ht, bind, Except.bind] at e
      exact ⟨t, by
        obtain ⟨A, v, h⟩ := emit_iff.mp e
        exact ⟨A, v, terms.read.mp ht, h⟩⟩
  · rintro ⟨t, A, v, src, ht, hv, rfl⟩
    simp only [translate, terms.read.mpr src]
    exact emit_ok ht hv

/-- The source AST is fixed by the external input syntax. The interpretation
    of the output does not call translate, emit, or render. -/
structure Faithful (input out : String) (n : Nat) (t : Term) (A : Ty) (v : Term) : Prop where
  source : Text TermG input t
  forms : File out t (encode t) v A n
  statements : Claims t (encode t) v A n
  type_exact : ∀ B, check [] (encode t) = some B ↔ Typed [] t B
  computation : ∀ u, Reach (encode t) (encode u) ↔ Steps t u
  no_extra : ∀ y, Reach (encode t) y → ∃ u, Steps t u ∧ encode u = y
  observations : ∀ b : Bool, Reach (encode t) (encode (.lit b)) ↔ Steps t (.lit b)
  displayed_value : ∀ w, Steps t w → Value w → w = v

theorem translate_correct (e : translate "lean" input n = .ok out) :
    ∃ t A v, Faithful input out n t A v := by
  obtain ⟨t, A, v, src, ht, hv, rfl⟩ := translate_iff.mp e
  have verified := certify rfl (run_both hv)
  refine ⟨t, A, v, src, file_form _ _ _ _ _, ⟨ht, roundtrip t, verified, ?_⟩,
    fun _ => type_iff, fun _ => steps_iff, fun _ h => reflect h rfl,
    fun _ => steps_iff, fun _ s val => unique s verified.1 val verified.2.1⟩
  rw [run_both hv]
  simp

theorem success_iff : (∃ out, translate "lean" input n = .ok out) ↔
    ∃ t A v, Text TermG input t ∧ Typed [] t A ∧ Within n t v := by
  constructor
  · rintro ⟨out, e⟩
    obtain ⟨t, A, v, src, ht, hv, _⟩ := translate_iff.mp e
    exact ⟨t, A, v, src, ht, hv⟩
  · rintro ⟨t, A, v, src, ht, hv⟩
    exact ⟨_, translate_iff.mpr ⟨t, A, v, src, ht, hv, rfl⟩⟩

theorem translate_total (src : Text TermG input t) (ht : Typed [] t A) :
    ∃ v k, Steps t v ∧ Value v ∧ ∀ n ≥ k, ∃ out,
      translate "lean" input n = .ok out ∧ Faithful input out n t A v := by
  obtain ⟨v, steps, val, _⟩ := terminates ht
  obtain ⟨k, hk⟩ := enough steps val
  refine ⟨v, k, steps, val, ?_⟩
  intro n hn
  have ok := (translate_iff (input := input) (n := n) (out := render t (encode t) v A n)).mpr
    ⟨t, A, v, src, ht, hk n hn, rfl⟩
  obtain ⟨u, B, w, good⟩ := translate_correct ok
  cases terms.unambiguous src good.source
  cases Option.some.inj ((complete ht).symm.trans (complete good.statements.typed))
  cases good.displayed_value v steps val
  exact ⟨_, ok, good⟩

theorem encode_correct (src : Text TermG input t) (n : Nat) :
    ∃ out, translate "encode" input n = .ok out ∧ Text TreeG out (encode t) ∧
      translate "decode" out n = .ok (showTerm t) ∧
      (∀ b : Bool, Reach (encode t) (encode (.lit b)) ↔ Steps t (.lit b)) :=
  ⟨_, encode_text src, printed_tree _, decode_text (printed_tree _) (roundtrip t),
    fun _ => steps_iff⟩

theorem encode_iff : translate "encode" input n = .ok out ↔
    ∃ t, Text TermG input t ∧ out = showTree (encode t) := by
  constructor
  · intro e
    cases h : readAll term input with
    | error => simp [translate, h, bind, Except.bind] at e
    | ok t =>
      rw [encode_text (terms.read.mp h)] at e
      exact ⟨t, terms.read.mp h, (Except.ok.inj e).symm⟩
  · rintro ⟨t, h, rfl⟩
    exact encode_text h

theorem decode_iff : translate "decode" input n = .ok out ↔
    ∃ t, Text TreeG input (encode t) ∧ out = showTerm t := by
  constructor
  · intro e
    cases h : readAll tree input with
    | error => simp [translate, h, bind, Except.bind] at e
    | ok x =>
      cases d : decode x with
      | none => simp [translate, h, bind, Except.bind, d] at e
      | some t =>
        rw [decode_text (trees.read.mp h) d] at e
        exact ⟨t, by rw [reverse d]; exact trees.read.mp h, (Except.ok.inj e).symm⟩
  · rintro ⟨t, h, rfl⟩
    exact decode_text h (roundtrip t)

/-- A malformed source cannot be repaired or ignored by the Lean backend. -/
theorem reject_iff : (∃ msg, translate "lean" input n = .error msg) ↔
    ¬∃ t A v, Text TermG input t ∧ Typed [] t A ∧ Within n t v := by
  rw [← success_iff]
  cases translate "lean" input n <;> simp

end AllYouNeedIsLean
