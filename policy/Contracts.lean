import Contracts.CoreLaws
import AllYouNeedIsLean

/- Independent review surface. Keep theorem types explicit here.
   References to the implementation belong on the right of :=. -/
namespace AllYouNeedIsLean.Policy
open STLC Core Codec Surface

theorem noExtra (t : Term) (y : Tree) (h : Reach (encode t) y) :
    ∃ u, Steps t u ∧ encode u = y := reflect h rfl

theorem typedIff (Γ : Ctx) (t : Term) (A : Ty) :
    check Γ (encode t) = some A ↔ Typed Γ t A := type_iff
theorem checker (Γ : Ctx) (t : Term) (A : Ty) :
    inferTy Γ t = some A ↔ Typed Γ t A := ⟨sound, complete⟩
theorem substitution (t u : Term) (σ : Sub) :
    replace (encode ∘ σ) (encode t) = encode u ↔ sub σ t = u := subst_iff t u σ
theorem oneStep (t : Term) (y : Tree) :
    next? (encode t) = some y ↔ ∃ u, Step t u ∧ encode u = y := step_iff t y
theorem computation (t u : Term) : Reach (encode t) (encode u) ↔ Steps t u := steps_iff
theorem executable (n : Nat) (t : Term) :
    runCore n (encode t) = (runSource n t).map encode := run_correspondence n t
theorem preservationLaw (s : Step t u) (ht : Typed Γ t A) : Typed Γ u A := preservation s ht
theorem singleStep (s : Step t u) (r : Step t v) : u = v := deterministic s r
theorem progressLaw (ht : Typed [] t A) : Value t ∨ ∃ u, Step t u := progress ht
theorem evaluation (ht : Typed [] t A) :
    ∃ v, Steps t v ∧ Value v ∧ Rel A v (closed t A) := terminates ht
theorem independent (ht : Typed [] t .bool) (b : Bool) :
    Steps t (.lit b) ↔ closed t .bool = b := bool_agreement ht b

-- C3. Preservation of information is separate from preservation of observations.
theorem recover (t : Term) : decode (encode t) = some t := roundtrip t
theorem inverse (h : decode x = some t) : encode t = x := reverse h
theorem injective (t u : Term) (h : encode t = encode u) : t = u := inj h
theorem prefixUnique (h : TermG xs t ys) (g : TermG xs u zs) :
    t = u ∧ ys = zs := terms.unique h g
theorem lexing (s : String) (ts : Tokens) : Lex (bytes s) ts ↔ tokens s = ts := lex_iff
theorem numeral (w : Word) (n : Nat) : number w = .ok n ↔ Decimal w n := number_iff
theorem parseOriginal (s : String) (t : Term) :
    readAll term s = .ok t ↔ ∃ ts, Lex (bytes s) ts ∧ TermG ts t [] := terms.read
theorem parseTarget (s : String) (x : Tree) :
    readAll tree s = .ok x ↔ ∃ ts, Lex (bytes s) ts ∧ TreeG ts x [] := trees.read
theorem originalText (h : Text TermG s t) (n : Nat) :
    (translate "encode" s n >>= fun u => translate "decode" u n) = .ok (showTerm t) :=
  text_roundtrip h n
theorem targetText (h : Text TreeG s x) (hx : decode x = some t) (n : Nat) :
    (translate "decode" s n >>= fun u => translate "encode" u n) = .ok (showTree x) :=
  text_reverse h hx n

-- C4. Composition compares observations pointwise, including the reverse implication.
section
variable {A B C D : Language}
  {a : Semantics A} {b : Semantics B} {c : Semantics C}
  {f : Translation A B} {g : Translation B C}
theorem left (f : Translation A B) : (Translation.identity B).comp f = f :=
  Translation.id_comp f
theorem right (f : Translation A B) : f.comp (.identity A) = f :=
  Translation.comp_id f
theorem assoc (h : Translation C D) (g : Translation B C) (f : Translation A B) :
    (h.comp g).comp f = h.comp (g.comp f) := Translation.assoc h g f
theorem idLaw (a : Semantics A) :
    ∀ t y, a t y ↔ ∃ x, a t x ∧ x = y := Equivalence.identity a
theorem compLaw
    (hg : ∀ t x, b t x → c (g.run t) (g.observe x))
    (hf : ∀ t x, a t x → b (f.run t) (f.observe x)) :
    ∀ t x, a t x → c (g.run (f.run t)) (g.observe (f.observe x)) :=
  Preservation.comp (g := g) (f := f) (a := a) (b := b) (c := c) hg hf
theorem composition
    (hg : ∀ t y, c (g.run t) y ↔ ∃ x, b t x ∧ g.observe x = y)
    (hf : ∀ t y, b (f.run t) y ↔ ∃ x, a t x ∧ f.observe x = y) :
    ∀ t y, c (g.run (f.run t)) y ↔ ∃ x, a t x ∧ g.observe (f.observe x) = y :=
  Equivalence.comp (g := g) (f := f) (a := a) (b := b) (c := c) hg hf
end

-- C5–C6. The external source, the concrete output, and a successful computation.
theorem output (h : translate "lean" s n = .ok out) :
    ∃ t A v, Text TermG s t ∧ File out t (encode t) v A n ∧ Typed [] t A ∧
      decode (encode t) = some t ∧ Steps t v ∧ Value v ∧ Reach (encode t) (encode v) ∧
      (∀ b : Bool, evalT (encode t) b ↔ evalS t b) ∧
      ((runCore n (encode t)).bind decode).map showTerm = some (showTerm v) := by
  obtain ⟨t, A, v, p⟩ := translate_correct h
  have q := p.statements
  exact ⟨t, A, v, p.source, p.forms, q.typed, q.recovered, q.verified.1,
    q.verified.2.1, q.verified.2.2, observation t, q.displayed⟩

theorem live (hs : Text TermG s t) (ht : Typed [] t A) :
    ∃ v k, Steps t v ∧ Value v ∧ ∀ n ≥ k, ∃ out,
      translate "lean" s n = .ok out ∧ File out t (encode t) v A n := by
  obtain ⟨v, k, e, val, h⟩ := translate_total hs ht
  refine ⟨v, k, e, val, ?_⟩
  intro n hn
  obtain ⟨o, ok, p⟩ := h n hn
  exact ⟨o, ok, p.forms⟩

theorem boolWitness (b : Bool) :
    evalS (.lit b) b ∧ evalT (encode (.lit b)) b ∧
    ¬evalS (.lit b) (!b) ∧ ¬evalT (encode (.lit b)) (!b) := by
  have bad : ¬evalS (.lit b) (!b) := by
    intro h
    have e : Term.lit b = Term.lit (!b) := unique .refl h .lit .lit
    cases b <;> contradiction
  exact ⟨Steps.refl, (observation _ _).mpr Steps.refl, bad,
    fun h => bad ((observation _ _).mp h)⟩

theorem literalInput (b : Bool) :
    ∃ out, translate "lean" (if b then "true" else "false") 0 = .ok out := by
  apply success_iff.mpr
  refine ⟨.lit b, .bool, .lit b, ?_, .lit, .stop .lit⟩
  cases b
  · exact printed_term (.lit false)
  · exact printed_term (.lit true)

theorem badTranslation :
    (∀ b : Bool, BoolExample.decode (BoolExample.flip.run b) = some b) ∧
    ¬(∀ t b, BoolExample.eval t b →
        BoolExample.eval (BoolExample.flip.run t) (BoolExample.flip.observe b)) :=
  ⟨BoolExample.roundtrip, BoolExample.not_preserving⟩

end AllYouNeedIsLean.Policy
