namespace AllYouNeedIsLean.Codec

-- The language has an ASCII vocabulary. Reading bytes avoids any implicit
-- replacement or normalization of non-ASCII input.
abbrev Word := List UInt8
abbrev Tokens := List Word

def bytes (s : String) : Word := s.toByteArray.data.toList

theorem bytes_append (a b : String) : bytes (a ++ b) = bytes a ++ bytes b := by
  simp only [bytes, String.toByteArray_append, ByteArray.data_append, Array.toList_append]

def Space (c : UInt8) : Prop := c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10
def Clean (w : Word) := ∀ c ∈ w, ¬Space c

/-- Nonempty maximal words separated by one or more ASCII separators. -/
inductive Lex : Word → Tokens → Prop where
  | nil : Lex [] []
  | gap : Space c → Lex cs ts → Lex (c :: cs) ts
  | last : w ≠ [] → Clean w → Lex w [w]
  | next : w ≠ [] → Clean w → Space c → Lex cs ts → Lex (w ++ c :: cs) (w :: ts)

def space (c : UInt8) : Bool := decide (c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10)

theorem space_iff (c : UInt8) : space c = true ↔ Space c := by
  simp [space, Space]

def flush (p : Word × Tokens) : Tokens :=
  match p.1 with
  | [] => p.2
  | _ :: _ => p.1 :: p.2

def scan : Word → Word × Tokens
  | [] => ([], [])
  | c :: cs =>
    let rest := scan cs
    if space c then ([], flush rest) else (c :: rest.1, rest.2)

def tokens (s : String) : Tokens := flush (scan (bytes s))

theorem scan_prefix (w cs : Word) (h : Clean w) :
    scan (w ++ cs) = (w ++ (scan cs).1, (scan cs).2) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have ne : space c ≠ true := fun e => h c (by simp) ((space_iff _).mp e)
    rw [List.cons_append, scan]
    simp only [ne, Bool.false_eq_true, ite_false, ih (fun x hx => h x (by simp [hx])), List.cons_append]

theorem scan_sound (cs : Word) :
    Clean (scan cs).1 ∧
    (cs = (scan cs).1 ∧ (scan cs).2 = [] ∨
      ∃ c rest, cs = (scan cs).1 ++ c :: rest ∧ Space c ∧ Lex rest (scan cs).2) ∧
    Lex cs (flush (scan cs)) := by
  induction cs with
  | nil => exact ⟨by simp [Clean, scan], .inl ⟨rfl, rfl⟩, .nil⟩
  | cons c cs ih =>
    obtain ⟨clean, parts, lex⟩ := ih
    rw [scan]
    by_cases h : space c = true
    · have ws := (space_iff _).mp h
      simp only [h, ite_true]
      exact ⟨by simp [Clean], .inr ⟨c, cs, rfl, ws, lex⟩, .gap ws lex⟩
    · simp only [h]
      have hc : Clean (c :: (scan cs).1) := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | e
        · exact fun x => h ((space_iff _).mpr x)
        · exact clean _ e
      refine ⟨hc, ?_⟩
      rcases parts with ⟨e, es⟩ | ⟨b, rest, e, eb, er⟩
      · refine ⟨.inl ⟨congrArg (List.cons c) e, es⟩, ?_⟩
        change Lex (c :: cs) ((c :: (scan cs).1) :: (scan cs).2)
        rw [es]
        exact (congrArg (List.cons c) e).symm ▸ Lex.last (by simp) hc
      · have eq := congrArg (List.cons c) e
        refine ⟨.inr ⟨b, rest, eq, eb, er⟩, ?_⟩
        exact eq.symm ▸ Lex.next (by simp) hc eb er

theorem Lex.complete (h : Lex cs ts) : flush (scan cs) = ts := by
  induction h with
  | nil => rfl
  | gap ws _ ih => simp [scan, (space_iff _).mpr ws, flush] at *; exact ih
  | @last w ne clean =>
    have h := scan_prefix w [] clean
    simp [scan] at h
    rw [h]
    cases w <;> first | contradiction | rfl
  | @next w c cs ts ne clean ws _ ih =>
    rw [scan_prefix _ _ clean]
    simp only [scan, (space_iff _).mpr ws, ite_true, ih, List.append_nil]
    cases w <;> first | contradiction | rfl

theorem lex_iff : Lex (bytes s) ts ↔ tokens s = ts :=
  ⟨Lex.complete, fun h => h ▸ (scan_sound (bytes s)).2.2⟩

theorem Lex.unique (a : Lex cs xs) (b : Lex cs ys) : xs = ys :=
  a.complete.symm.trans b.complete

theorem scan_sep (a b : Word) :
    scan (a ++ 32 :: b) = ((scan a).1, (scan a).2 ++ flush (scan b)) := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, scan, ih]
    cases h : scan cs with
    | mk w ts => cases w <;> cases space c <;> rfl

theorem tokens_sep (s t : String) :
    tokens (s ++ " " ++ t) = tokens s ++ tokens t := by
  unfold tokens
  rw [bytes_append, bytes_append, List.append_assoc]
  change flush (scan (bytes s ++ 32 :: bytes t)) = _
  rw [scan_sep]
  cases scan (bytes s) with
  | mk w ts => cases w <;> rfl

/-- Decimal positional notation. A separator must be preceded and followed by a digit. -/
inductive Digits : Nat → Bool → Word → Nat → Prop where
  | endNum : Digits a false [] a
  | digit : 48 ≤ c.toNat → c.toNat < 58 →
      Digits (10*a + (c.toNat - 48)) false cs n → Digits a need (c :: cs) n
  | sep : Digits a true cs n → Digits a false (95 :: cs) n

abbrev Decimal := Digits 0 true

def readDigits (a : Nat) (need : Bool) : Word → Option Nat
  | [] => if need then none else some a
  | c :: cs =>
    if 48 ≤ c.toNat ∧ c.toNat < 58 then
      readDigits (10*a + (c.toNat - 48)) false cs
    else if c = 95 ∧ need = false then readDigits a true cs
    else none

theorem digits_iff : readDigits a need cs = some n ↔ Digits a need cs n := by
  constructor
  · induction cs generalizing a need with
    | nil => cases need <;> simp [readDigits]; rintro rfl; exact .endNum
    | cons c cs ih =>
      rw [readDigits]
      split
      · rename_i h
        exact fun e => .digit h.1 h.2 (ih e)
      · split
        · rename_i h
          obtain ⟨rfl, rfl⟩ := h
          exact fun e => .sep (ih e)
        · intro e; contradiction
  · intro h
    induction h with
    | endNum => rfl
    | digit lo hi _ ih => simp only [readDigits, lo, hi, and_self, ite_true, ih]
    | sep _ ih => exact ih

def number (w : Word) : Except String Nat :=
  match readDigits 0 true w with
  | some i => .ok i
  | none => .error "expected decimal natural number"

theorem number_iff : number w = .ok i ↔ Decimal w i := by
  unfold number Decimal
  rw [← digits_iff]
  cases readDigits 0 true w <;> simp

theorem Digits.clean (h : Digits a need cs n) : Clean cs := by
  induction h with
  | endNum => simp [Clean]
  | digit lo hi _ ih =>
    intro x e
    rcases List.mem_cons.mp e with rfl | hx
    · intro ws; rcases ws with rfl | rfl | rfl | rfl <;> revert lo <;> decide
    · exact ih _ hx
  | sep _ ih =>
    intro x e
    rcases List.mem_cons.mp e with rfl | hx
    · unfold Space; decide
    · exact ih _ hx

theorem digit_byte {d : Nat} (h : d < 10) (cs : List Char) :
    bytes (String.ofList (d.digitChar :: cs)) =
      UInt8.ofNat (48+d) :: bytes (String.ofList cs) := by
  unfold bytes
  rw [String.toByteArray_ofList, List.utf8Encode_cons, ByteArray.data_append,
    Array.toList_append, String.toByteArray_ofList]
  have e : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
      d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Direct induction on Lean's decimal printer, with an arbitrary digit suffix. -/
theorem digits_aux (fuel n : Nat) (cs : List Char) (lt : n < fuel)
    (tail : Digits n false (bytes (String.ofList cs)) out) :
    Decimal (bytes (String.ofList (Nat.toDigitsCore 10 fuel n cs))) out := by
  induction fuel generalizing n cs with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ f ih =>
    have small : n % 10 < 10 := by omega
    have step : ∀ e, Digits (n / 10) e
        (bytes (String.ofList ((n % 10).digitChar :: cs))) out := by
      intro e
      rw [digit_byte small]
      have eq : (UInt8.ofNat (48 + n % 10)).toNat = 48 + n % 10 := by
        change (48 + n % 10) % 256 = _; omega
      apply Digits.digit (by omega) (by omega)
      rw [eq, show 10 * (n / 10) + (48 + n % 10 - 48) = n by omega]
      exact tail
    rw [Nat.toDigitsCore.eq_2]
    split
    · rename_i h
      have result := step true
      rw [h] at result
      exact result
    · exact ih _ _ (by omega) (step false)

theorem decimal_print (n : Nat) : Decimal (bytes (toString n)) n := by
  rw [Nat.toString_eq_ofList_toDigits]
  exact digits_aux (n+1) n [] (by omega) Digits.endNum

theorem tokens_nat (n : Nat) : tokens (toString n) = [bytes (toString n)] := by
  have h := decimal_print n
  apply lex_iff.mp
  apply Lex.last _ h.clean
  intro e
  rw [e] at h
  cases h

end AllYouNeedIsLean.Codec
