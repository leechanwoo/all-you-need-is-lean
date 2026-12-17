import AllYouNeedIsLean.Evidence

namespace AllYouNeedIsLean.Laws
open STLC Core Proof Judgment
-- The STLC profile admits exactly the represented subtrees at each premise.
inductive TreeRule : Proof Tree → Judgment Tree → Prop where
  | var : Γ[i]? = some A → TreeRule (leaf (.typing Γ (.slot i) A)) (.typing Γ (.slot i) A)
  | lit : TreeRule (leaf (.typing Γ (.atom (if (b : Bool) then 1 else 0)) .bool)) (.typing Γ (.atom (if (b : Bool) then 1 else 0)) .bool)
  | lam : TreeRule p (.typing (A::Γ) (encode t) B) →
      TreeRule (one (.typing Γ (.binder (pack A) (encode t)) (.arr A B)) p) (.typing Γ (.binder (pack A) (encode t)) (.arr A B))
  | app : TreeRule p (.typing Γ (encode f) (.arr A B)) → TreeRule q (.typing Γ (encode x) A) →
      TreeRule (two (.typing Γ (.pair (encode f) (encode x)) B) p q) (.typing Γ (.pair (encode f) (encode x)) B)
  | branch : TreeRule p (.typing Γ (encode c) .bool) → TreeRule q (.typing Γ (encode l) A) → TreeRule r (.typing Γ (encode u) A) →
      TreeRule (three (.typing Γ (.select (encode c) (encode l) (encode u)) A) p q r) (.typing Γ (.select (encode c) (encode l) (encode u)) A)
  | bool : TreeRule (leaf (.val (.atom (if (b : Bool) then 1 else 0)))) (.val (.atom (if (b : Bool) then 1 else 0)))
  | funVal : TreeRule (leaf (.val (.binder (pack A) (encode t)))) (.val (.binder (pack A) (encode t)))
  | fn : TreeRule p (.reduces (encode f) (encode g)) →
      TreeRule (one (.reduces (.pair (encode f) (encode x)) (.pair (encode g) (encode x))) p) (.reduces (.pair (encode f) (encode x)) (.pair (encode g) (encode x)))
  | arg : TreeRule p (.val (encode f)) → TreeRule q (.reduces (encode x) (encode y)) →
      TreeRule (two (.reduces (.pair (encode f) (encode x)) (.pair (encode f) (encode y))) p q) (.reduces (.pair (encode f) (encode x)) (.pair (encode f) (encode y)))
  | apply : TreeRule p (.val (encode x)) →
      TreeRule (one (.reduces (.pair (.binder (pack A) (encode t)) (encode x)) (replace (push (encode x) Tree.slot) (encode t))) p) (.reduces (.pair (.binder (pack A) (encode t)) (encode x)) (replace (push (encode x) Tree.slot) (encode t)))
  | cond : TreeRule p (.reduces (encode c) (encode d)) →
      TreeRule (one (.reduces (.select (encode c) (encode l) (encode r)) (.select (encode d) (encode l) (encode r))) p) (.reduces (.select (encode c) (encode l) (encode r)) (.select (encode d) (encode l) (encode r)))
  | yes : TreeRule (leaf (.reduces (.select (.atom 1) (encode l) (encode r)) (encode l))) (.reduces (.select (.atom 1) (encode l) (encode r)) (encode l))
  | no : TreeRule (leaf (.reduces (.select (.atom 0) (encode l) (encode r)) (encode r))) (.reduces (.select (.atom 0) (encode l) (encode r)) (encode r))


theorem rules_forward (h : Derives p j) : TreeRule (p.map encode) (j.map encode) := by
  induction h <;> simp only [Proof.map,Judgment.map,encode] at *
  all_goals try rw [← beta_encode]
  all_goals constructor <;> assumption

theorem back_encode (t : Term) : back (encode t) = t := by simp [back]

theorem rules_reverse (h : TreeRule q k) : Derives (q.map back) (k.map back) := by
  have lit (b : Bool) : back (.atom (if b then 1 else 0)) = .lit b := back_encode (.lit b)
  have lam (a : Ty) (t : Term) : back (.binder (pack a) (encode t)) = .lam a t := back_encode (.lam a t)
  have ap (t u : Term) : back (.pair (encode t) (encode u)) = .app t u := back_encode (.app t u)
  have sel (c t u : Term) : back (.select (encode c) (encode t) (encode u)) = .branch c t u :=
    back_encode (.branch c t u)
  have fn (a : Ty) (t x : Term) :
      back (.pair (.binder (pack a) (encode t)) (encode x)) = .app (.lam a t) x :=
    back_encode (.app (.lam a t) x)
  have yes (t u : Term) : back (.select (.atom 1) (encode t) (encode u)) = .branch (.lit true) t u :=
    back_encode (.branch (.lit true) t u)
  have no (t u : Term) : back (.select (.atom 0) (encode t) (encode u)) = .branch (.lit false) t u :=
    back_encode (.branch (.lit false) t u)
  induction h <;> simp only [Proof.map,Judgment.map,beta_encode,back_encode,lit,lam,ap,sel,fn,yes,no] at *
  all_goals constructor <;> assumption


theorem rule_roundtrip (h : TreeRule q k) :
    (q.map back).map encode = q ∧ (k.map back).map encode = k := by
  induction h <;>
    simp only [Proof.map, Judgment.map, beta_encode, back, decode, unpack_pack, roundtrip,
      Option.getD_some, encode] at *
  all_goals simp_all [encode]
  all_goals rename_i b; cases b <;> rfl
end AllYouNeedIsLean.Laws