import AllYouNeedIsLean.EndToEnd

/- The policy is stated before choosing a total evaluator or a reader. -/
namespace AllYouNeedIsLean
open STLC Core Codec Surface

def Valid (s : String) := ∃ t A, Text TermG s t ∧ Typed [] t A

def Least (t v : Term) (n : Nat) :=
  Within n t v ∧ ∀ m w, Within m t w → n ≤ m

structure Output (s o : String) (t : Term) (A : Ty) (v : Term) (n : Nat) : Prop where
  source : Text TermG s t
  typed : Typed [] t A
  cost : Least t v n
  form : File o t (encode t) v A n
  statements : Claims t (encode t) v A n
  observations : ∀ b : Bool, Reach (encode t) (.atom (if b then 1 else 0)) ↔ Steps t (.lit b)
  reflection : ∀ x, Reach (encode t) x → ∃ u, Steps t u ∧ encode u = x

structure VerifiedTranslation (compile : String → Except String String)
    (read : String → Option Term)
    (accepts : String → Term → Tree → Term → Ty → Nat → Prop) : Prop where
  domain : ∀ s, (∃ o, compile s = .ok o) ↔ Valid s
  accurate : ∀ s o, compile s = .ok o → ∃ t A v n, Output s o t A v n ∧
    accepts o t (encode t) v A n ∧ read o = some t
  inverse : ∀ s o t, compile s = .ok o → read o = some t → compile (showTerm t) = .ok o
  semantics : ∀ s t A, Text TermG s t → Typed [] t A →
    ∃ o v n, compile s = .ok o ∧ Output s o t A v n ∧ read o = some t
  unique : ∀ o t x v A n u y w B m, File o t x v A n → File o u y w B m →
    t = u ∧ x = y ∧ v = w ∧ A = B ∧ n = m

end AllYouNeedIsLean
