namespace AllYouNeedIsLean

/-- If decoding recovers every input, encoding never identifies distinct inputs. -/
theorem encode_injective {Source Target : Type}
    (encode : Source → Target) (decode : Target → Option Source)
    (roundtrip : ∀ x, decode (encode x) = some x)
    {x y : Source} (h : encode x = encode y) : x = y := by
  have decoded := congrArg decode h
  rw [roundtrip, roundtrip] at decoded
  exact Option.some.inj decoded

structure Language where
  Term : Type
  Obs : Type

abbrev Semantics (L : Language) := L.Term → L.Obs → Prop

structure Translation (A B : Language) where
  run : A.Term → B.Term
  observe : A.Obs → B.Obs

variable {A B C D : Language}
  {a : Semantics A} {b : Semantics B} {c : Semantics C}
  {f : Translation A B} {g : Translation B C}

def Preservation (a : Semantics A) (b : Semantics B) (f : Translation A B) :=
  ∀ t x, a t x → b (f.run t) (f.observe x)

/-- The entire target observation set is the image of the source observation set. -/
def Equivalence (a : Semantics A) (b : Semantics B) (f : Translation A B) :=
  ∀ t y, b (f.run t) y ↔ ∃ x, a t x ∧ f.observe x = y

namespace Translation

def identity (A : Language) : Translation A A := ⟨id, id⟩

def comp (g : Translation B C) (f : Translation A B) : Translation A C :=
  ⟨g.run ∘ f.run, g.observe ∘ f.observe⟩

theorem id_comp (f : Translation A B) : comp (identity B) f = f := rfl
theorem comp_id (f : Translation A B) : comp f (identity A) = f := rfl

theorem assoc (h : Translation C D) (g : Translation B C) (f : Translation A B) :
    comp (comp h g) f = comp h (comp g f) := rfl

theorem injective (f : Translation A B) (decode : B.Term → Option A.Term)
    (rt : ∀ t, decode (f.run t) = some t) {x y} (e : f.run x = f.run y) : x = y :=
  encode_injective f.run decode rt e
end Translation

theorem Preservation.identity (a : Semantics A) :
    Preservation a a (.identity A) := fun _ _ h => h

theorem Preservation.comp (hg : Preservation b c g) (hf : Preservation a b f) :
    Preservation a c (g.comp f) := fun t x h => hg _ _ (hf t x h)

theorem Equivalence.preserve (h : Equivalence a b f) : Preservation a b f :=
  fun t x hx => (h t _).mpr ⟨x, hx, rfl⟩

theorem Equivalence.identity (a : Semantics A) : Equivalence a a (.identity A) := by
  intro t y
  constructor
  · exact fun h => ⟨y, h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

theorem Equivalence.comp (hg : Equivalence b c g) (hf : Equivalence a b f) :
    Equivalence a c (g.comp f) := by
  intro t z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := (hg _ _).mp hz
    obtain ⟨x, hx, rfl⟩ := (hf _ _).mp hy
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hg.preserve _ _ (hf.preserve _ _ hx)

namespace BoolExample
def lang : Language := ⟨Bool, Bool⟩
def eval : Semantics lang := fun t x => t = x

theorem exists_result (t : Bool) : ∃ x, eval t x := ⟨t, rfl⟩
theorem distinct : eval true true ∧ eval false false ∧ ¬eval true false ∧ ¬eval false true :=
  ⟨rfl, rfl, Bool.noConfusion, Bool.noConfusion⟩

-- Observation labels are fixed by the specification, even for a broken implementation.
def flip : Translation lang lang := ⟨Bool.not, id⟩
def decode (x : Bool) := some (!x)

theorem roundtrip (t : Bool) : decode (flip.run t) = some t := by cases t <;> rfl
theorem flip_injective {x y : Bool} (e : flip.run x = flip.run y) : x = y :=
  flip.injective decode roundtrip e
theorem not_preserving : ¬Preservation eval eval flip :=
  fun h => distinct.2.2.2 (h true true rfl)

theorem rejects_empty : ¬Preservation eval (fun _ _ => False) (.identity lang) :=
  fun h => h true true rfl

theorem rejects_extra : ¬Equivalence eval (fun _ _ => True) (.identity lang) := by
  intro h
  obtain ⟨x, hx, rfl⟩ := (h true false).mp trivial
  exact distinct.2.2.1 hx

end BoolExample
end AllYouNeedIsLean
