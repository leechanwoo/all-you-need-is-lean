import AllYouNeedIsLean.Reader
import AllYouNeedIsLean.Evidence
namespace AllYouNeedIsLean.Laws
open STLC Core Codec Total

theorem reflect_obs {L M : Language} {a : Semantics L} {b : Semantics M}
    {f : Translation L M} (h : Equivalence a b f)
    (mono : ∀ x y, f.observe x = f.observe y → x = y) (t : L.Term) (x : L.Obs) :
    b (f.run t) (f.observe x) ↔ a t x := by
  constructor
  · intro e
    obtain ⟨y,p,q⟩ := (h t _).mp e
    cases mono _ _ q
    exact p
  · exact h.preserve _ _

theorem bool_fixed (a b : Bool) : translation.observe a = translation.observe b ↔ a = b :=
  Iff.rfl

def Iso (f : α → β) (g : β → α) := (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y

theorem iso_comp {f : α → β} {g : β → α} {p : β → γ} {q : γ → β}
    (a : Iso f g) (b : Iso p q) : Iso (p ∘ f) (g ∘ q) :=
  ⟨fun x => by simp only [Function.comp_apply,b.1,a.1],
   fun y => by simp only [Function.comp_apply,a.2,b.2]⟩

theorem partial_comp (f : α → Option β) (g : β → Option γ) (x : α) :
    (∀ z, (f x).bind g = some z ↔ ∃ y, f x = some y ∧ g y = some z) ∧
    ((f x).bind g = none ↔ f x = none ∨ ∃ y, f x = some y ∧ g y = none) := by
  cases f x <;> simp

abbrev S (Γ : Ctx) (A : Ty) := { t // Typed Γ t A }
abbrev T (Γ : Ctx) (A : Ty) := { x // check Γ x = some A }
def up (t : S Γ A) : T Γ A := ⟨encode t.val,type_iff.mpr t.property⟩
theorem back_typed (x : T Γ A) : Typed Γ (back x.val) A := by
  obtain ⟨x,h⟩ := x
  obtain ⟨t,rfl,a,_⟩ := image h
  simpa [back] using a
def down (x : T Γ A) : S Γ A := ⟨back x.val,back_typed x⟩
theorem typed_iso (Γ : Ctx) (A : Ty) : Iso (@up Γ A) down := by
  constructor
  · intro t; apply Subtype.ext; simp [up,down,back]
  · rintro ⟨x,h⟩
    obtain ⟨t,rfl,_,_⟩ := image h
    apply Subtype.ext; simp [up,down,back]

def src (A : Ty) : Language := ⟨S [] A,Bool⟩
def ir (A : Ty) : Language := ⟨T [] A,Bool⟩
def dst : Language := ⟨Except String String,Bool⟩
def first (A : Ty) : Translation (src A) (ir A) := ⟨up,id⟩
def second (A : Ty) : Translation (ir A) dst := ⟨fun x => dispatch none (down x).val,id⟩
def obsS (A : Ty) : Semantics (src A) := fun t b => Steps t.val (Term.lit b)
def obsT (A : Ty) : Semantics (ir A) := fun x b => Reach x.val (encode (.lit b))
def obsD : Semantics dst := fun file b => ∃ o f, file = Except.ok o ∧ Reader.extract o = .ok f ∧
  f.result = Term.lit b

theorem stage1 (A : Ty) : Equivalence (obsS A) (obsT A) (first A) := by
  intro t b
  exact exact_results t.val b

theorem render_dispatch (ht : Typed [] t A) :
    ∃ v n, Steps t v ∧ Value v ∧ dispatch none t = .ok (render t (encode t) v A n) := by
  obtain ⟨n,v,_,e,p⟩ := compile_valid (printed_term t) ht
  unfold compile compileWith at e
  rw [read_term] at e
  exact ⟨v,n,p.statements.verified.1,p.statements.verified.2.1,e⟩

theorem stage2 (A : Ty) : Equivalence (obsT A) obsD (second A) := by
  rintro ⟨x,h⟩ b
  obtain ⟨t,rfl,ht,_⟩ := image h
  obtain ⟨v,n,r,hv,e⟩ := render_dispatch ht
  change obsD (dispatch none (back (encode t))) b ↔
    ∃ a : Bool, Reach (encode t) (encode (.lit a)) ∧ a = b
  simp only [back,roundtrip,Option.getD_some,e,obsD,steps_iff]
  constructor
  · rintro ⟨o,f,a,g,k⟩
    have ao := Except.ok.inj a
    subst o
    rw [Reader.file_fields (Surface.file_form ..)] at g
    cases g
    change v = Term.lit b at k
    exact ⟨b,by rw [← k]; exact r,rfl⟩
  · rintro ⟨a,s,rfl⟩
    exact ⟨_,_,rfl,Reader.file_fields (Surface.file_form ..),STLC.unique r s hv .lit⟩

theorem pipeline (h : Text TermG s t) (ht : Typed [] t A) :
    Equivalence (obsS A) obsD ((second A).comp (first A)) ∧
    ((second A).comp (first A)).run ⟨t,ht⟩ = compile s := by
  refine ⟨(stage2 A).comp (stage1 A),?_⟩
  change dispatch none (back (encode t)) = _
  simp [compile,compileWith,terms.read.mpr h,back]
end AllYouNeedIsLean.Laws
