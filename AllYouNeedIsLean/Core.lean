import AllYouNeedIsLean.Foundation
import AllYouNeedIsLean.Evaluation

namespace AllYouNeedIsLean.Core
open STLC

/-- A first-order tree. The second child of binder introduces one variable.
    The STLC vocabulary uses atoms 0/1 as literals and 2 as the Bool type. -/
inductive Tree where
  | atom (tag : Nat)
  | slot (index : Nat)
  | binder (annotation body : Tree)
  | pair (left right : Tree)
  | select (test yes no : Tree)
  deriving DecidableEq, Repr

open Tree
def pack : Ty → Tree
  | .bool => atom 2
  | .arr A B => pair (pack A) (pack B)

def unpack : Tree → Option Ty
  | atom 2 => some .bool
  | pair a b => return .arr (← unpack a) (← unpack b)
  | _ => none

def encode : Term → Tree
  | .var i => slot i
  | .lit b => atom (if b then 1 else 0)
  | .lam a t => binder (pack a) (encode t)
  | .app f x => pair (encode f) (encode x)
  | .branch c l r => select (encode c) (encode l) (encode r)

def decode : Tree → Option Term
  | slot i => some (.var i)
  | atom 0 => some (.lit false)
  | atom 1 => some (.lit true)
  | binder a t => return .lam (← unpack a) (← decode t)
  | pair f x => return .app (← decode f) (← decode x)
  | select c l r => return .branch (← decode c) (← decode l) (← decode r)
  | _ => none

@[simp] theorem unpack_pack (a : Ty) : unpack (pack a) = some a := by
  induction a <;> simp [pack, unpack, *]

@[simp] theorem roundtrip (t : Term) : decode (encode t) = some t := by
  induction t with
  | lit b => cases b <;> rfl
  | _ => simp [encode, decode, *]

theorem pack_unpack (h : unpack a = some A) : pack A = a := by
  induction a generalizing A with
  | atom n => match n with
    | 2 => cases h; rfl
    | 0 | 1 | _+3 => contradiction
  | pair a b ia ib =>
    simp [unpack, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [pack, ia hx, ib hy]
  | _ => contradiction

theorem reverse (h : decode a = some t) : encode t = a := by
  induction a generalizing t with
  | atom n => match n with
    | 0 | 1 => cases h; rfl
    | _+2 => contradiction
  | slot i => cases h; rfl
  | binder a b _ ib =>
    simp [decode, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [encode, pack_unpack hx, ib hy]
  | pair a b ia ib =>
    simp [decode, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [encode, ia hx, ib hy]
  | select c l r ic il ir =>
    simp [decode, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
    rw [encode, ic hx, il hy, ir hz]

theorem inj {x y} (h : encode x = encode y) : x = y :=
  encode_injective encode decode roundtrip h

def check (Γ : Ctx) : Tree → Option Ty
  | slot i => Γ[i]?
  | atom n => if n < 2 then some .bool else none
  | binder a t => do
    let A ← unpack a
    return .arr A (← check (A :: Γ) t)
  | pair f x => match check Γ f, check Γ x with
    | some (.arr A B), some X => if A = X then some B else none
    | _, _ => none
  | select c l r => match check Γ c, check Γ l, check Γ r with
    | some .bool, some A, some B => if A = B then some A else none
    | _, _, _ => none

theorem check_encode (t : Term) (Γ : Ctx) : check Γ (encode t) = inferTy Γ t := by
  induction t generalizing Γ with
  | lit b => cases b <;> rfl
  | lam a t ih => simp [encode, check, inferTy, ih]; cases inferTy (a :: Γ) t <;> rfl
  | _ => simp [encode, check, inferTy, *] <;> rfl

theorem type_iff : check Γ (encode t) = some A ↔ Typed Γ t A := by
  rw [check_encode]; exact ⟨sound, complete⟩

def rename (ρ : Ren) : Tree → Tree
  | slot i => slot (ρ i)
  | binder a t => binder a (rename (liftR ρ) t)
  | pair f x => pair (rename ρ f) (rename ρ x)
  | select c l r => select (rename ρ c) (rename ρ l) (rename ρ r)
  | atom n => atom n

def push (v : Tree) (σ : Nat → Tree) : Nat → Tree
  | 0 => v
  | i+1 => σ i

def replace (σ : Nat → Tree) : Tree → Tree
  | slot i => σ i
  | binder a t => binder a (replace (push (slot 0) (fun i => rename Nat.succ (σ i))) t)
  | pair f x => pair (replace σ f) (replace σ x)
  | select c l r => select (replace σ c) (replace σ l) (replace σ r)
  | atom n => atom n

theorem rename_encode (t : Term) (ρ : Ren) : rename ρ (encode t) = encode (ren ρ t) := by
  induction t generalizing ρ <;> simp [rename, ren, encode, *]

theorem replace_encode (t : Term) (σ : Sub) :
    replace (encode ∘ σ) (encode t) = encode (sub σ t) := by
  induction t generalizing σ with
  | lam A t ih =>
    have eq : push (slot 0) (fun i => rename Nat.succ (encode (σ i))) = encode ∘ liftS σ := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact rename_encode _ _
    simp only [encode, replace, sub, Function.comp_apply, eq, ih]
  | _ => simp [encode, replace, sub, *]

theorem subst_iff (t u : Term) (σ : Sub) :
    replace (encode ∘ σ) (encode t) = encode u ↔ sub σ t = u := by
  rw [replace_encode]; exact ⟨inj, congrArg encode⟩

def value : Tree → Bool
  | atom n => n < 2
  | binder .. => true
  | _ => false

def next? : Tree → Option Tree
  | pair f x =>
    if value f then
      if value x then match f with
        | binder _ t => some (replace (push x slot) t)
        | _ => none
      else (next? x).map (pair f)
    else (next? f).map (fun f' => pair f' x)
  | select c l r => match c with
    | atom 1 => some l
    | atom 0 => some r
    | _ => (next? c).map (fun y => select y l r)
  | _ => none

theorem value_encode (t : Term) : value (encode t) = isVal t := by
  cases t with
  | lit b => cases b <;> rfl
  | _ => rfl

theorem beta_encode (t x : Term) :
    replace (push (encode x) slot) (encode t) = encode (beta t x) := by
  have eq : push (encode x) slot = encode ∘ cons x Term.var := by
    funext i; cases i <;> rfl
  rw [eq, replace_encode]; rfl

theorem next_encode (t : Term) : next? (encode t) = (step? t).map encode := by
  induction t with
  | app f x ihf ihx =>
    simp only [encode, next?, value_encode, ihf, ihx, step?]
    split
    · split
      · cases f <;> simp [encode, beta_encode]
      · cases step? x <;> rfl
    · cases step? f <;> rfl
  | branch c l r ih _ _ =>
    simp only [encode, next?, step?]
    cases c with
    | lit b => cases b <;> rfl
    | _ => simp only [encode] at *; rw [ih]; simp [Option.map_map, Function.comp_def, encode]
  | _ => rfl

theorem step_iff (t : Term) (y : Tree) :
    next? (encode t) = some y ↔ ∃ u, Step t u ∧ encode u = y := by
  rw [next_encode, Option.map_eq_some_iff]
  exact ⟨fun ⟨u, h, e⟩ => ⟨u, step_sound h, e⟩, fun ⟨u, h, e⟩ => ⟨u, step_exec h, e⟩⟩

inductive Reach : Tree → Tree → Prop where
  | refl : Reach t t
  | more : next? t = some u → Reach u v → Reach t v

theorem forward (h : Steps t u) : Reach (encode t) (encode u) := by
  induction h with
  | refl => exact .refl
  | more s _ ih => exact .more ((step_iff _ _).mpr ⟨_, s, rfl⟩) ih

theorem reflect (h : Reach x y) (e : x = encode t) :
    ∃ u, Steps t u ∧ encode u = y := by
  induction h generalizing t with
  | refl => exact ⟨t, .refl, e.symm⟩
  | more s _ ih =>
    rw [e] at s
    obtain ⟨u, step, rfl⟩ := (step_iff _ _).mp s
    obtain ⟨v, steps, eq⟩ := ih rfl
    exact ⟨v, .more step steps, eq⟩

theorem steps_iff : Reach (encode t) (encode u) ↔ Steps t u := by
  refine ⟨fun h => ?_, forward⟩
  obtain ⟨v, s, e⟩ := reflect h rfl
  rwa [inj e] at s

def source : Language := ⟨Term, Bool⟩
def target : Language := ⟨Tree, Bool⟩
def translation : Translation source target := ⟨encode, id⟩
def evalS : Semantics source := fun t b => Steps t (.lit b)
def evalT : Semantics target := fun x b => Reach x (encode (.lit b))

theorem exact_results : Equivalence evalS evalT translation := by
  intro t b
  constructor
  · exact fun h => ⟨b, steps_iff.mp h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact forward hx

end AllYouNeedIsLean.Core
