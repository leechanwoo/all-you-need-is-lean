import AllYouNeedIsLean.Lexer
import AllYouNeedIsLean.Backend

namespace AllYouNeedIsLean.Codec
open STLC Core

/-- Each production relates an input stream to its AST and its exact unused suffix. -/
inductive TyG : Tokens → Ty → Tokens → Prop where
  | bool : TyG (bytes "bool" :: xs) .bool xs
  | arr : TyG xs a ys → TyG ys b zs → TyG (bytes "arr" :: xs) (.arr a b) zs

inductive TermG : Tokens → Term → Tokens → Prop where
  | yes : TermG (bytes "true" :: xs) (.lit true) xs
  | no : TermG (bytes "false" :: xs) (.lit false) xs
  | var : Decimal w i → TermG (bytes "var" :: w :: xs) (.var i) xs
  | lam : TyG xs a ys → TermG ys t zs → TermG (bytes "lam" :: xs) (.lam a t) zs
  | app : TermG xs f ys → TermG ys x zs → TermG (bytes "app" :: xs) (.app f x) zs
  | branch : TermG xs c ys → TermG ys l zs → TermG zs r ws →
      TermG (bytes "if" :: xs) (.branch c l r) ws

inductive TreeG : Tokens → Tree → Tokens → Prop where
  | atom : Decimal w i → TreeG (bytes "atom" :: w :: xs) (.atom i) xs
  | slot : Decimal w i → TreeG (bytes "slot" :: w :: xs) (.slot i) xs
  | binder : TreeG xs a ys → TreeG ys t zs → TreeG (bytes "binder" :: xs) (.binder a t) zs
  | pair : TreeG xs f ys → TreeG ys x zs → TreeG (bytes "pair" :: xs) (.pair f x) zs
  | select : TreeG xs c ys → TreeG ys l zs → TreeG zs r ws →
      TreeG (bytes "select" :: xs) (.select c l r) ws

abbrev Parser (α : Type) := Tokens → Except String (α × Tokens)
abbrev Grammar (α : Type) := Tokens → α → Tokens → Prop

def numeric (f : Nat → α) : Parser α
  | [] => .error "missing natural number"
  | w :: ts => return (f (← number w), ts)

def two (f : α → β → γ) (p : Parser α) (q : Parser β) (xs : Tokens) :
    Except String (γ × Tokens) := do
  let (x, ys) ← p xs
  let (y, zs) ← q ys
  return (f x y, zs)

def three (f : α → α → α → α) (p : Parser α) (xs : Tokens) :
    Except String (α × Tokens) := do
  let (x, ys) ← p xs
  two (f x) p p ys

def ty : Nat → Parser Ty
  | n+1, k :: ts =>
    if k = bytes "bool" then .ok (.bool, ts)
    else if k = bytes "arr" then two .arr (ty n) (ty n) ts
    else .error "expected bool or arr"
  | _, _ => .error "missing type"

def term : Nat → Parser Term
  | n+1, k :: ts =>
    if k = bytes "true" then .ok (.lit true, ts)
    else if k = bytes "false" then .ok (.lit false, ts)
    else if k = bytes "var" then numeric .var ts
    else if k = bytes "lam" then two .lam (ty n) (term n) ts
    else if k = bytes "app" then two .app (term n) (term n) ts
    else if k = bytes "if" then three .branch (term n) ts
    else .error "unknown STLC constructor"
  | _, _ => .error "missing STLC term"

def tree : Nat → Parser Tree
  | n+1, k :: ts =>
    if k = bytes "atom" then numeric .atom ts
    else if k = bytes "slot" then numeric .slot ts
    else if k = bytes "binder" then two .binder (tree n) (tree n) ts
    else if k = bytes "pair" then two .pair (tree n) (tree n) ts
    else if k = bytes "select" then three .select (tree n) ts
    else .error "unknown Core constructor"
  | _, _ => .error "missing Core tree"

def readAll (parse : Nat → Parser α) (s : String) : Except String α := do
  let ts := tokens s
  let (a, []) ← parse ts.length ts | throw "trailing input"
  return a

theorem numeric_ok {f : Nat → α} (e : numeric f xs = .ok (x, zs)) :
    ∃ w n, xs = w :: zs ∧ Decimal w n ∧ f n = x := by
  cases xs with
  | nil => contradiction
  | cons w ws =>
    rw [numeric] at e
    cases h : number w with
    | error => rw [h] at e; contradiction
    | ok n =>
      rw [h] at e; cases e
      exact ⟨w, n, rfl, number_iff.mp h, rfl⟩

theorem two_ok {f : α → β → γ} {p : Parser α} {q : Parser β}
    (e : two f p q xs = .ok (t, zs)) :
    ∃ x ys y, p xs = .ok (x, ys) ∧ q ys = .ok (y, zs) ∧ f x y = t := by
  unfold two at e
  cases h : p xs with
  | error => rw [h] at e; contradiction
  | ok v =>
    obtain ⟨x, ys⟩ := v
    rw [h] at e
    change (do let (y, rs) ← q ys; pure (f x y, rs)) = Except.ok (t, zs) at e
    cases k : q ys with
    | error => rw [k] at e; contradiction
    | ok v =>
      obtain ⟨y, rs⟩ := v
      rw [k] at e; cases e
      exact ⟨x, ys, y, rfl, k, rfl⟩

theorem three_ok {f : α → α → α → α} {p : Parser α}
    (e : three f p xs = .ok (t, ws)) :
    ∃ x ys y zs z, p xs = .ok (x, ys) ∧ p ys = .ok (y, zs) ∧
      p zs = .ok (z, ws) ∧ f x y z = t := by
  unfold three at e
  cases h : p xs with
  | error => rw [h] at e; contradiction
  | ok v =>
    obtain ⟨x, ys⟩ := v
    rw [h] at e
    change two (f x) p p ys = .ok (t, ws) at e
    obtain ⟨y, zs, z, ey, ez, rfl⟩ := two_ok e
    exact ⟨x, ys, y, zs, z, rfl, ey, ez, rfl⟩

theorem ty_sound (e : ty n xs = .ok (t, zs)) : TyG xs t zs := by
  induction n generalizing xs t zs with
  | zero => contradiction
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons k ts =>
      rw [ty] at e
      split at e
      · subst k; cases e; exact .bool
      split at e
      · subst k
        obtain ⟨_, _, _, h, g, rfl⟩ := two_ok e
        exact .arr (ih h) (ih g)
      contradiction

theorem term_sound (e : term n xs = .ok (t, zs)) : TermG xs t zs := by
  induction n generalizing xs t zs with
  | zero => contradiction
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons k ts =>
      rw [term] at e
      split at e
      · subst k; cases e; exact .yes
      split at e
      · subst k; cases e; exact .no
      split at e
      · subst k
        obtain ⟨_, _, rfl, h, rfl⟩ := numeric_ok e
        exact .var h
      split at e
      · subst k
        obtain ⟨_, _, _, h, g, rfl⟩ := two_ok e
        exact .lam (ty_sound h) (ih g)
      split at e
      · subst k
        obtain ⟨_, _, _, h, g, rfl⟩ := two_ok e
        exact .app (ih h) (ih g)
      split at e
      · subst k
        obtain ⟨_, _, _, _, _, h, g, l, rfl⟩ := three_ok e
        exact .branch (ih h) (ih g) (ih l)
      contradiction

theorem tree_sound (e : tree n xs = .ok (t, zs)) : TreeG xs t zs := by
  induction n generalizing xs t zs with
  | zero => contradiction
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons k ts =>
      rw [tree] at e
      split at e
      · subst k
        obtain ⟨_, _, rfl, h, rfl⟩ := numeric_ok e
        exact .atom h
      split at e
      · subst k
        obtain ⟨_, _, rfl, h, rfl⟩ := numeric_ok e
        exact .slot h
      split at e
      · subst k
        obtain ⟨_, _, _, h, g, rfl⟩ := two_ok e
        exact .binder (ih h) (ih g)
      split at e
      · subst k
        obtain ⟨_, _, _, h, g, rfl⟩ := two_ok e
        exact .pair (ih h) (ih g)
      split at e
      · subst k
        obtain ⟨_, _, _, _, _, h, g, l, rfl⟩ := three_ok e
        exact .select (ih h) (ih g) (ih l)
      contradiction

theorem TyG.shrinks (h : TyG xs a ys) : ys.length < xs.length := by
  induction h <;> simp only [List.length_cons] <;> omega

theorem TermG.shrinks (h : TermG xs a ys) : ys.length < xs.length := by
  induction h with
  | lam ha _ ih => exact Nat.lt_succ_of_lt (Nat.lt_trans ih ha.shrinks)
  | _ => simp only [List.length_cons] <;> omega

theorem TreeG.shrinks (h : TreeG xs a ys) : ys.length < xs.length := by
  induction h <;> simp only [List.length_cons] <;> omega

theorem numeric_intro (f : Nat → α) (h : Decimal w n) :
    numeric f (w :: xs) = .ok (f n, xs) := by
  rw [numeric, number_iff.mpr h]; rfl

theorem two_intro (f : α → β → γ) {p : Parser α} {q : Parser β}
    (hx : p xs = .ok (x, ys)) (hy : q ys = .ok (y, zs)) :
    two f p q xs = .ok (f x y, zs) := by
  unfold two
  rw [hx]
  change (do let (b, rest) ← q ys; pure (f x b, rest)) = Except.ok _
  rw [hy]; rfl

theorem three_intro (f : α → α → α → α) {p : Parser α}
    (hx : p xs = .ok (x, ys)) (hy : p ys = .ok (y, zs)) (hz : p zs = .ok (z, ws)) :
    three f p xs = .ok (f x y z, ws) := by
  unfold three
  rw [hx]
  exact two_intro (f x) hy hz

theorem TyG.complete (h : TyG xs a ys) (fuel : xs.length ≤ n) : ty n xs = .ok (a, ys) := by
  induction h generalizing n <;> cases n <;> simp only [List.length_cons] at fuel
  all_goals try exact False.elim (by omega)
  case bool.succ => rfl
  case arr.succ ha _ ia ib n =>
    have := ha.shrinks
    exact two_intro Ty.arr (ia (n := n) (by omega)) (ib (n := n) (by omega))

theorem TermG.complete (h : TermG xs a ys) (fuel : xs.length ≤ n) : term n xs = .ok (a, ys) := by
  induction h generalizing n <;> cases n <;> simp only [List.length_cons] at fuel
  all_goals try exact False.elim (by omega)
  case yes.succ => rfl
  case no.succ => rfl
  case var.succ e _ => exact numeric_intro Term.var e
  case lam.succ ha _ it n =>
    have := ha.shrinks
    exact two_intro Term.lam (ha.complete (n := n) (by omega)) (it (n := n) (by omega))
  case app.succ hf _ i j n =>
    have := hf.shrinks
    exact two_intro Term.app (i (n := n) (by omega)) (j (n := n) (by omega))
  case branch.succ hc hl _ i j k n =>
    have := hc.shrinks
    have := hl.shrinks
    exact three_intro Term.branch (i (n := n) (by omega)) (j (n := n) (by omega))
      (k (n := n) (by omega))

theorem TreeG.complete (h : TreeG xs a ys) (fuel : xs.length ≤ n) : tree n xs = .ok (a, ys) := by
  induction h generalizing n <;> cases n <;> simp only [List.length_cons] at fuel
  all_goals try exact False.elim (by omega)
  case atom.succ e _ => exact numeric_intro Tree.atom e
  case slot.succ e _ => exact numeric_intro Tree.slot e
  case binder.succ ha _ i j n =>
    have := ha.shrinks
    exact two_intro Tree.binder (i (n := n) (by omega)) (j (n := n) (by omega))
  case pair.succ hf _ i j n =>
    have := hf.shrinks
    exact two_intro Tree.pair (i (n := n) (by omega)) (j (n := n) (by omega))
  case select.succ hc hl _ i j k n =>
    have := hc.shrinks
    have := hl.shrinks
    exact three_intro Tree.select (i (n := n) (by omega)) (j (n := n) (by omega))
      (k (n := n) (by omega))

end AllYouNeedIsLean.Codec
