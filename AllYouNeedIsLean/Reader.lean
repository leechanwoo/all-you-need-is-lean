import AllYouNeedIsLean.Total

namespace AllYouNeedIsLean.Reader
open STLC Core Codec Surface

-- Parse fields from the generated syntax. Delimiters of the fixed template
-- are checked separately by exact re-rendering before CLI acceptance.
def delimiter (c : UInt8) : UInt8 :=
  if c = 40 ∨ c = 41 ∨ c = 46 ∨ c = 10 then 32 else c

def keyword (w : Word) : Tokens :=
  if w = bytes "lit" then [] else if w = bytes "branch" then [bytes "if"] else [w]

def wordsOf (cs : Word) := (flush (scan (cs.map delimiter))).flatMap keyword
def words (s : String) := wordsOf (bytes s)

theorem join (a b : String) (c : String) (h : (bytes c).map delimiter = [32]) :
    words (a ++ c ++ b) = words a ++ words b := by
  unfold words wordsOf
  rw [bytes_append, bytes_append, List.append_assoc, List.map_append, List.map_append, h]
  rw [List.singleton_append, scan_sep]
  cases scan ((bytes a).map delimiter) with
  | mk w ts => cases w <;> simp [flush]

theorem sep (a b : String) : words (a ++ " " ++ b) = words a ++ words b :=
  join a b " " rfl

theorem close (a : String) : words (a ++ ")") = words a := by
  have h := join a "" ")" rfl
  rw [String.append_empty, show words "" = [] by rfl, List.append_nil] at h
  exact h

theorem digits_safe (h : Digits a need w n) :
    w.map delimiter = w ∧ ∀ c ∈ w, (48 ≤ c.toNat ∧ c.toNat < 58) ∨ c = 95 := by
  induction h with
  | endNum => simp
  | digit lo hi _ ih =>
    rename_i c _
    have hd : delimiter c = c := by
      unfold delimiter
      apply ite_eq_right
      rintro (rfl | rfl | rfl | rfl) <;> revert lo <;> decide
    exact ⟨by rw [List.map_cons, hd, ih.1], by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact .inl ⟨lo, hi⟩
      · exact ih.2 _ h⟩
  | sep _ ih =>
    refine ⟨by rw [List.map_cons, ih.1]; rfl, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact .inr rfl
    · exact ih.2 _ h

theorem number_words (h : Decimal (bytes s) n) : words s = [bytes s] := by
  have safe := digits_safe h
  have ne : bytes s ≠ [] := by intro e; rw [e] at h; cases h
  have lex := lex_iff.mp (Lex.last ne h.clean)
  have nz : bytes s ≠ bytes "lit" := by
    intro e
    have := safe.2 108 (by rw [e]; exact List.Mem.head _)
    revert this; decide
  have nb : bytes s ≠ bytes "branch" := by
    intro e
    have := safe.2 98 (by rw [e]; exact List.Mem.head _)
    revert this; decide
  unfold words wordsOf
  rw [safe.1, show flush (scan (bytes s)) = _ from lex]
  simp only [List.flatMap_cons, List.flatMap_nil, keyword, ite_eq_right nz, ite_eq_right nb, List.append_nil]

theorem type_tokens (h : TypeForm s a) (rest : Tokens) : TyG (words s ++ rest) a rest := by
  induction h generalizing rest with
  | bool => exact .bool
  | arr _ _ i j =>
    simp only [close, sep, List.append_assoc]
    exact .arr (i _) (j _)

theorem term_tokens (h : TermForm s t) (rest : Tokens) : TermG (words s ++ rest) t rest := by
  induction h generalizing rest with
  | yes => exact .yes
  | no => exact .no
  | var d => rw [close, show "(.var " = "(.var" ++ " " by rfl, sep, number_words d]; exact .var d
  | lam a _ i =>
    simp only [close, sep, List.append_assoc]
    exact .lam (type_tokens a _) (i _)
  | app _ _ i j =>
    simp only [close, sep, List.append_assoc]
    exact .app (i _) (j _)
  | branch _ _ _ i j k =>
    simp only [close, sep, List.append_assoc]
    exact .branch (i _) (j _) (k _)

theorem tree_tokens (h : TreeForm s x) (rest : Tokens) : TreeG (words s ++ rest) x rest := by
  induction h generalizing rest with
  | atom d => rw [close, show "(.atom " = "(.atom" ++ " " by rfl, sep, number_words d]; exact .atom d
  | slot d => rw [close, show "(.slot " = "(.slot" ++ " " by rfl, sep, number_words d]; exact .slot d
  | binder _ _ i j =>
    simp only [close, sep, List.append_assoc]
    exact .binder (i _) (j _)
  | pair _ _ i j =>
    simp only [close, sep, List.append_assoc]
    exact .pair (i _) (j _)
  | select _ _ _ i j k =>
    simp only [close, sep, List.append_assoc]
    exact .select (i _) (j _) (k _)

structure Fields where
  original : Term
  program : Tree
  result : Term
  type : Ty
  fuel : Nat
  deriving DecidableEq

def introText := "import AllYouNeedIsLean\nopen AllYouNeedIsLean AllYouNeedIsLean.STLC AllYouNeedIsLean.Core\nnamespace Generated\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n\ndef original : Term :="
def progText := "def program : Tree :="
def resText := "def result : Term :="
def typeText := "\ntheorem typed : Typed [] original"
def proofText := ":= sound rfl\ntheorem recovered : decode program = some original := rfl\ntheorem verified : Steps original result ∧ Value result ∧ Reach program (encode result) :=\n  certify (n :="
def evalText := " rfl rfl\n\n#eval (((runCore "
def endText := " program).bind decode).map Codec.showTerm).getD \"no result\"\nend Generated"

def after (label : String) (ts : Tokens) := ts.drop (words label).length

def readFields (ts : Tokens) : Except String Fields := do
  let ts := after introText ts
  let (t, ts) ← term ts.length ts
  let ts := after progText ts
  let (x, ts) ← tree ts.length ts
  let ts := after resText ts
  let (v, ts) ← term ts.length ts
  let ts := after typeText ts
  let (a, ts) ← ty ts.length ts
  let w :: _ := after proofText ts | throw "missing budget"
  return ⟨t, x, v, a, ← number w⟩

def extract (s : String) := readFields (words s)

theorem drop_header (h : String) (ts : Tokens) : after h (words h ++ ts) = ts :=
  List.drop_left

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
theorem file_fields (h : File o t x v A n) : extract o = .ok ⟨t, x, v, A, n⟩ := by
  cases h with
  | @mk src t ir x dst v typ A k n hs hi hd ht hk =>
    unfold extract
    rw [show "import AllYouNeedIsLean\nopen AllYouNeedIsLean AllYouNeedIsLean.STLC AllYouNeedIsLean.Core\nnamespace Generated\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n\ndef original : Term := " =
          introText ++ " " by rfl,
        show "\ndef program : Tree := " = "\n" ++ (progText ++ " ") by rfl,
        show "\ndef result : Term := " = "\n" ++ (resText ++ " ") by rfl,
        show "\n\ntheorem typed : Typed [] original " = "\n" ++ (typeText ++ " ") by rfl,
        show " := sound rfl\ntheorem recovered : decode program = some original := rfl\ntheorem verified : Steps original result ∧ Value result ∧ Reach program (encode result) :=\n  certify (n := " = " " ++ (proofText ++ " ") by rfl,
        show ") rfl rfl\n\n#eval (((runCore " = ")" ++ evalText by rfl]
    have splice (a b c d : String) (e : (bytes b).map delimiter = [32]) :
        words (a ++ (b ++ (c ++ " ")) ++ d) = words a ++ (words c ++ words d) := by
      rw [show a ++ (b ++ (c ++ " ")) ++ d = a ++ b ++ (c ++ " " ++ d) by simp only [String.append_assoc], join _ _ b e, sep]
    have last (a b c : String) : words (a ++ (")" ++ b) ++ k ++ c) =
        words a ++ words (b ++ k ++ c) := by
      rw [show a ++ (")" ++ b) ++ k ++ c = a ++ ")" ++ (b ++ k ++ c) by simp only [String.append_assoc], join _ _ ")" rfl]
    rw [last, splice _ _ _ _ rfl, splice _ _ _ _ rfl, splice _ _ _ _ rfl,
        splice _ _ _ _ rfl, sep, number_words hk]
    simp only [List.append_assoc, List.singleton_append]
    unfold readFields
    simp only [drop_header, (term_tokens hs _).complete (Nat.le_refl _),
      (tree_tokens hi _).complete (Nat.le_refl _), (term_tokens hd _).complete (Nat.le_refl _),
      (type_tokens ht _).complete (Nat.le_refl _), bind, Except.bind, number_iff.mpr hk]
    rfl

theorem unique (a : File o t x v A n) (b : File o u y w B m) :
    t = u ∧ x = y ∧ v = w ∧ A = B ∧ n = m :=
  Fields.mk.inj (Except.ok.inj ((file_fields a).symm.trans (file_fields b)))

def recover (s : String) : Option Term := do
  let f ← (extract s).toOption
  let o ← (emit f.original f.fuel).toOption
  if s = o ∨ s = o ++ "\n" then some f.original else none

theorem read_render (ht : Typed [] t A) (r : Within n t v)
    (eq : s = render t (encode t) v A n ∨ s = render t (encode t) v A n ++ "\n") :
    recover s = some t := by
  have e : extract s = .ok ⟨t, encode t, v, A, n⟩ := by
    rcases eq with rfl | rfl
    · exact file_fields (file_form ..)
    · have h := join (render t (encode t) v A n) "" "\n" rfl
      rw [String.append_empty, show words "" = [] by rfl, List.append_nil] at h
      unfold extract
      rw [h]
      exact file_fields (file_form ..)
  unfold recover
  rw [e]
  change (emit t n).toOption.bind _ = _
  rw [emit_ok ht r]
  exact ite_eq_left eq

theorem inverse (h : Total.compile s = .ok o) (e : recover o = some t) :
    Total.compile (showTerm t) = .ok o := by
  obtain ⟨u,A,v,n,p,rfl⟩ := Total.compile_correct h
  rw [read_render p.typed p.cost.1 (.inl rfl)] at e
  cases e
  unfold Total.compile Total.compileWith at *
  rw [read_term, ← terms.read.mpr p.source]
  exact h

theorem normal_iff (a : Text TermG s t) (b : Text TermG z u) :
    normalize term showTerm s = normalize term showTerm z ↔ t = u := by
  unfold normalize
  rw [terms.read.mpr a, terms.read.mpr b]
  change Except.ok (ε := String) (showTerm t) = .ok (showTerm u) ↔ _
  constructor
  · intro h
    have e := Except.ok.inj h
    exact terms.unambiguous (printed_term _) (e.symm ▸ printed_term u)
  · rintro rfl; rfl

end AllYouNeedIsLean.Reader
