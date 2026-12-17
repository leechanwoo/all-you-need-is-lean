import AllYouNeedIsLean.Text

namespace AllYouNeedIsLean.Surface
open STLC Core Codec

/- A concrete language of Lean certificates, interpreted by constructor
   introduction. No production invokes an encoder, printer, parser, or runner.
   Literal chunks include the exact punctuation, whitespace and proof terms. -/
inductive TypeForm : String → Ty → Prop where
  | bool : TypeForm ".bool" .bool
  | arr : TypeForm s a → TypeForm t b →
      TypeForm ("(.arr " ++ s ++ " " ++ t ++ ")") (.arr a b)

inductive TermForm : String → Term → Prop where
  | yes : TermForm "(.lit true)" (.lit true)
  | no : TermForm "(.lit false)" (.lit false)
  | var : Decimal (bytes s) i → TermForm ("(.var " ++ s ++ ")") (.var i)
  | lam : TypeForm s a → TermForm t x →
      TermForm ("(.lam " ++ s ++ " " ++ t ++ ")") (.lam a x)
  | app : TermForm s f → TermForm t x →
      TermForm ("(.app " ++ s ++ " " ++ t ++ ")") (.app f x)
  | branch : TermForm s c → TermForm t l → TermForm u r →
      TermForm ("(.branch " ++ s ++ " " ++ t ++ " " ++ u ++ ")") (.branch c l r)

inductive TreeForm : String → Tree → Prop where
  | atom : Decimal (bytes s) i → TreeForm ("(.atom " ++ s ++ ")") (.atom i)
  | slot : Decimal (bytes s) i → TreeForm ("(.slot " ++ s ++ ")") (.slot i)
  | binder : TreeForm s a → TreeForm t x →
      TreeForm ("(.binder " ++ s ++ " " ++ t ++ ")") (.binder a x)
  | pair : TreeForm s f → TreeForm t x →
      TreeForm ("(.pair " ++ s ++ " " ++ t ++ ")") (.pair f x)
  | select : TreeForm s c → TreeForm t l → TreeForm u r →
      TreeForm ("(.select " ++ s ++ " " ++ t ++ " " ++ u ++ ")") (.select c l r)

/-- Concrete file syntax indexed by the meanings of its three definitions,
    the claimed type and the common budget of the proof and display command. -/
inductive File : String → Term → Tree → Term → Ty → Nat → Prop where
  | mk : TermForm src t → TreeForm ir x → TermForm dst v → TypeForm tyStr A →
      Decimal (bytes budget) n →
      File ("import AllYouNeedIsLean\nopen AllYouNeedIsLean AllYouNeedIsLean.STLC AllYouNeedIsLean.Core\nnamespace Generated\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n\ndef original : Term := " ++ src ++
        "\ndef program : Tree := " ++ ir ++ "\ndef result : Term := " ++ dst ++
        "\n\ntheorem typed : Typed [] original " ++ tyStr ++
        " := sound rfl\ntheorem recovered : decode program = some original := rfl\ntheorem verified : Steps original result ∧ Value result ∧ Reach program (encode result) :=\n  certify (n := " ++ budget ++
        ") rfl rfl\n\n#eval (((runCore " ++ budget ++
        " program).bind decode).map Codec.showTerm).getD \"no result\"\nend Generated") t x v A n

/-- Interpretation of the proof statements and of the computation displayed by #eval. -/
structure Claims (t : Term) (x : Tree) (v : Term) (A : Ty) (n : Nat) : Prop where
  typed : Typed [] t A
  recovered : decode x = some t
  verified : Steps t v ∧ Value v ∧ Reach x (encode v)
  displayed : ((runCore n x).bind decode).map showTerm = some (showTerm v)

theorem type_form (a : Ty) : TypeForm (leanTy a) a := by
  induction a with
  | bool => exact .bool
  | arr _ _ i j => exact .arr i j

theorem term_form (t : Term) : TermForm (leanTerm t) t := by
  induction t with
  | lit b => cases b; exact .no; exact .yes
  | var n => exact .var (decimal_print n)
  | lam a _ i => exact .lam (type_form a) i
  | app _ _ i j => exact .app i j
  | branch _ _ _ i j k => exact .branch i j k

theorem tree_form (x : Tree) : TreeForm (leanTree x) x := by
  induction x with
  | atom n => exact .atom (decimal_print n)
  | slot n => exact .slot (decimal_print n)
  | binder _ _ i j => exact .binder i j
  | pair _ _ i j => exact .pair i j
  | select _ _ _ i j k => exact .select i j k

theorem file_form (t x v A n) : File (render t x v A n) t x v A n :=
  .mk (term_form t) (tree_form x) (term_form v) (type_form A) (decimal_print n)

end AllYouNeedIsLean.Surface
