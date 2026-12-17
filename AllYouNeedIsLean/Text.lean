import AllYouNeedIsLean.Codec

namespace AllYouNeedIsLean.Codec
open STLC Core

/-- Whole-text syntax, independent of scan, parse order, and fuel. -/
def Text (G : Grammar α) (s : String) (a : α) :=
  ∃ ts, Lex (bytes s) ts ∧ G ts a []

structure Correct (G : Grammar α) (p : Nat → Parser α) : Prop where
  sound : ∀ {n xs a ys}, p n xs = .ok (a, ys) → G xs a ys
  complete : ∀ {n xs a ys}, G xs a ys → xs.length ≤ n → p n xs = .ok (a, ys)

theorem types : Correct TyG ty := ⟨ty_sound, TyG.complete⟩
theorem terms : Correct TermG term := ⟨term_sound, TermG.complete⟩
theorem trees : Correct TreeG tree := ⟨tree_sound, TreeG.complete⟩

variable {G : Grammar α} {p : Nat → Parser α}

theorem Correct.unique (rule : Correct G p) (a : G xs x ys) (b : G xs y zs) :
    x = y ∧ ys = zs := by
  have h := (rule.complete a (Nat.le_refl _)).symm.trans (rule.complete b (Nat.le_refl _))
  cases h
  exact ⟨rfl, rfl⟩

theorem Correct.read (rule : Correct G p) :
    readAll p s = .ok x ↔ Text G s x := by
  unfold readAll
  constructor
  · intro e
    cases h : p (tokens s).length (tokens s) with
    | error => simp only [h] at e; contradiction
    | ok result =>
      obtain ⟨a, ys⟩ := result
      simp only [h] at e
      cases ys with
      | nil => cases e; exact ⟨_, lex_iff.mpr rfl, rule.sound h⟩
      | cons => contradiction
  · rintro ⟨xs, lex, g⟩
    rw [← lex_iff.mp lex] at g
    simp only [rule.complete g (Nat.le_refl _)]
    rfl

theorem Correct.reject (rule : Correct G p) :
    (∃ msg, readAll p s = .error msg) ↔ ¬∃ x, Text G s x := by
  simp only [← rule.read]
  cases readAll p s <;> simp

theorem Correct.trailing (rule : Correct G p) (h : G (tokens s) x (y :: ys)) :
    readAll p s = .error "trailing input" := by
  unfold readAll
  simp only [rule.complete h (Nat.le_refl _)]
  rfl

theorem Correct.unambiguous (rule : Correct G p) (h : Text G s x) (k : Text G s y) :
    x = y := by
  have e := (rule.read.mpr h).symm.trans (rule.read.mpr k)
  cases e; rfl

theorem showTy_grammar (a : Ty) (zs : Tokens) : TyG (tokens (showTy a) ++ zs) a zs := by
  induction a generalizing zs with
  | bool => exact .bool
  | arr a b ia ib =>
    simp only [showTy, tokens_sep, List.append_assoc]
    exact .arr (ia _) (ib _)

theorem showTerm_grammar (t : Term) (zs : Tokens) :
    TermG (tokens (showTerm t) ++ zs) t zs := by
  induction t generalizing zs with
  | lit b => cases b; exact .no; exact .yes
  | var i => rw [showTerm, tokens_sep, tokens_nat]; exact .var (decimal_print i)
  | lam a t ih =>
    simp only [showTerm, tokens_sep, List.append_assoc]
    exact .lam (showTy_grammar a _) (ih _)
  | app _ _ i j =>
    simp only [showTerm, tokens_sep, List.append_assoc]
    exact .app (i _) (j _)
  | branch _ _ _ i j k =>
    simp only [showTerm, tokens_sep, List.append_assoc]
    exact .branch (i _) (j _) (k _)

theorem showTree_grammar (x : Tree) (zs : Tokens) :
    TreeG (tokens (showTree x) ++ zs) x zs := by
  induction x generalizing zs with
  | atom i => rw [showTree, tokens_sep, tokens_nat]; exact .atom (decimal_print i)
  | slot i => rw [showTree, tokens_sep, tokens_nat]; exact .slot (decimal_print i)
  | binder _ _ i j =>
    simp only [showTree, tokens_sep, List.append_assoc]
    exact .binder (i _) (j _)
  | pair _ _ i j =>
    simp only [showTree, tokens_sep, List.append_assoc]
    exact .pair (i _) (j _)
  | select _ _ _ i j k =>
    simp only [showTree, tokens_sep, List.append_assoc]
    exact .select (i _) (j _) (k _)

theorem printed_type (a : Ty) : Text TyG (showTy a) a :=
  ⟨_, lex_iff.mpr rfl, by simpa using showTy_grammar a []⟩
theorem printed_term (t : Term) : Text TermG (showTerm t) t :=
  ⟨_, lex_iff.mpr rfl, by simpa using showTerm_grammar t []⟩
theorem printed_tree (x : Tree) : Text TreeG (showTree x) x :=
  ⟨_, lex_iff.mpr rfl, by simpa using showTree_grammar x []⟩

theorem read_term (t : Term) : readAll term (showTerm t) = .ok t :=
  terms.read.mpr (printed_term t)
theorem read_tree (x : Tree) : readAll tree (showTree x) = .ok x :=
  trees.read.mpr (printed_tree x)

def normalize (p : Nat → Parser α) (print : α → String) (s : String) :=
  (readAll p s).map print

theorem normalize_text (rule : Correct G p) (print : α → String)
    (canon : ∀ a, Text G (print a) a) (h : Text G s x) :
    normalize p print s = .ok (print x) ∧ normalize p print (print x) = .ok (print x) := by
  unfold normalize
  rw [rule.read.mpr h, rule.read.mpr (canon x)]
  exact ⟨rfl, rfl⟩

theorem encode_text (h : Text TermG s t) :
    translate "encode" s n = .ok (showTree (encode t)) := by
  simp only [translate, terms.read.mpr h]; rfl

theorem decode_text (h : Text TreeG s x) (hx : decode x = some t) :
    translate "decode" s n = .ok (showTerm t) := by
  simp only [translate, trees.read.mpr h, hx, bind, Except.bind]
  rfl

theorem text_roundtrip (h : Text TermG s t) (n : Nat) :
    (translate "encode" s n >>= fun y => translate "decode" y n) = .ok (showTerm t) := by
  rw [encode_text h]
  exact decode_text (n := n) (printed_tree _) (roundtrip t)

theorem text_reverse (h : Text TreeG s x) (hx : decode x = some t) (n : Nat) :
    (translate "decode" s n >>= fun y => translate "encode" y n) = .ok (showTree x) := by
  rw [decode_text h hx]
  exact (encode_text (n := n) (printed_term t)).trans (by rw [reverse hx])

end AllYouNeedIsLean.Codec
