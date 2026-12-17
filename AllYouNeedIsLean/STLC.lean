namespace AllYouNeedIsLean.STLC

inductive Ty where
  | bool
  | arr (dom cod : Ty)
  deriving DecidableEq, Repr

inductive Term where
  | var (index : Nat)
  | lit (value : Bool)
  | lam (dom : Ty) (body : Term)
  | app (fn arg : Term)
  | branch (cond yes no : Term)
  deriving DecidableEq, Repr

abbrev Ctx := List Ty
open Term

def inferTy (Γ : Ctx) : Term → Option Ty
  | var i => Γ[i]?
  | lit _ => some .bool
  | lam A t => (inferTy (A :: Γ) t).map (.arr A)
  | app f x => match inferTy Γ f, inferTy Γ x with
    | some (.arr A B), some X => if A = X then some B else none
    | _, _ => none
  | branch c l r => match inferTy Γ c, inferTy Γ l, inferTy Γ r with
    | some .bool, some A, some B => if A = B then some A else none
    | _, _, _ => none

inductive Typed : Ctx → Term → Ty → Prop where
  | var : Γ[i]? = some A → Typed Γ (.var i) A
  | lit : Typed Γ (.lit b) .bool
  | lam : Typed (A :: Γ) t B → Typed Γ (.lam A t) (.arr A B)
  | app : Typed Γ f (.arr A B) → Typed Γ x A → Typed Γ (.app f x) B
  | branch : Typed Γ c .bool → Typed Γ l A → Typed Γ r A → Typed Γ (.branch c l r) A

variable {Γ Δ : Ctx} {A B : Ty} {t u v : Term}

theorem complete (h : Typed Γ t A) : inferTy Γ t = some A := by
  induction h <;> simp_all [inferTy]

theorem sound (h : inferTy Γ t = some A) : Typed Γ t A := by
  induction t generalizing Γ A with
  | var i => exact .var h
  | lit b => simp [inferTy] at h; subst A; exact .lit
  | lam B t ih =>
    simp [inferTy] at h
    obtain ⟨C, e, rfl⟩ := h
    exact .lam (ih e)
  | app f x ihf ihx =>
    simp only [inferTy] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.some.injEq] at h
    subst_vars
    exact .app (ihf (by assumption)) (ihx (by assumption))
  | branch c l r ihc ihl ihr =>
    simp only [inferTy] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.some.injEq] at h
    subst_vars
    exact .branch (ihc (by assumption)) (ihl (by assumption)) (ihr (by assumption))

abbrev Ren := Nat → Nat
abbrev Sub := Nat → Term

def liftR (ρ : Ren) : Ren
  | 0 => 0
  | i+1 => ρ i + 1

def ren (ρ : Ren) : Term → Term
  | var i => var (ρ i)
  | lit b => lit b
  | lam A t => lam A (ren (liftR ρ) t)
  | app f x => app (ren ρ f) (ren ρ x)
  | branch c l r => branch (ren ρ c) (ren ρ l) (ren ρ r)

def cons (v : Term) (σ : Sub) : Sub
  | 0 => v
  | i+1 => σ i

def liftS (σ : Sub) := cons (var 0) (fun i => ren Nat.succ (σ i))

def sub (σ : Sub) : Term → Term
  | var i => σ i
  | lit b => lit b
  | lam A t => lam A (sub (liftS σ) t)
  | app f x => app (sub σ f) (sub σ x)
  | branch c l r => branch (sub σ c) (sub σ l) (sub σ r)

def beta (t v : Term) := sub (cons v var) t

theorem rename_typed (h : Typed Γ t A) (ρ : Ren)
    (ok : ∀ i T, Γ[i]? = some T → Δ[ρ i]? = some T) :
    Typed Δ (ren ρ t) A := by
  induction h generalizing Δ ρ with
  | var e => exact .var (ok _ _ e)
  | lit => exact .lit
  | app _ _ f x => exact .app (f ρ ok) (x ρ ok)
  | branch _ _ _ c l r => exact .branch (c ρ ok) (l ρ ok) (r ρ ok)
  | lam _ ih =>
    apply Typed.lam
    apply ih
    intro i T e
    cases i with
    | zero => exact e
    | succ i => simpa [liftR] using ok i T (by simpa using e)

theorem sub_typed (h : Typed Γ t A) (σ : Sub)
    (ok : ∀ i T, Γ[i]? = some T → Typed Δ (σ i) T) :
    Typed Δ (sub σ t) A := by
  induction h generalizing Δ σ with
  | var e => exact ok _ _ e
  | lit => exact .lit
  | app _ _ f x => exact .app (f σ ok) (x σ ok)
  | branch _ _ _ c l r => exact .branch (c σ ok) (l σ ok) (r σ ok)
  | lam _ ih =>
    apply Typed.lam
    apply ih
    intro i T e
    cases i with
    | zero => exact .var e
    | succ i =>
      apply rename_typed (ok i T (by simpa using e)) Nat.succ
      intro j U ej
      simpa using ej

end AllYouNeedIsLean.STLC
namespace AllYouNeedIsLean.STLC
open Term
inductive Value : Term → Prop where
  | lit : Value (.lit b)
  | lam : Value (.lam A t)

inductive Step : Term → Term → Prop where
  | fn : Step f f' → Step (.app f x) (.app f' x)
  | arg : Value f → Step x x' → Step (.app f x) (.app f x')
  | apply : Value x → Step (.app (.lam A t) x) (beta t x)
  | cond : Step c c' → Step (.branch c l r) (.branch c' l r)
  | yes : Step (.branch (.lit true) l r) l
  | no : Step (.branch (.lit false) l r) r

theorem preservation (s : Step t u) (h : Typed Γ t A) : Typed Γ u A := by
  induction s generalizing Γ A with
  | fn _ ih => cases h with | app f x => exact .app (ih f) x
  | arg _ _ ih => cases h with | app f x => exact .app f (ih x)
  | apply =>
    cases h with
    | app f x =>
      cases f with
      | lam body =>
        apply sub_typed body
        intro i T e
        cases i with
        | zero => simp at e; subst_vars; exact x
        | succ i => exact .var (by simpa using e)
  | cond _ ih => cases h with | branch c l r => exact .branch (ih c) l r
  | yes => cases h; assumption
  | no => cases h; assumption

def isVal : Term → Bool
  | .lam .. | .lit .. => true
  | _ => false

def step? : Term → Option Term
  | app f x =>
    if isVal f then
      if isVal x then match f with
        | lam _ t => some (beta t x)
        | _ => none
      else (step? x).map (app f)
    else (step? f).map (fun f' => app f' x)
  | branch c l r =>
    match c with
    | lit true => some l
    | lit false => some r
    | _ => (step? c).map (fun c' => branch c' l r)
  | _ => none

theorem value_test (h : Value t) : isVal t = true := by cases h <;> rfl
theorem step_test (h : Step t u) : isVal t = false := by cases h <;> rfl
theorem normal (h : Value t) : step? t = none := by cases h <;> rfl

theorem step_exec (h : Step t u) : step? t = some u := by
  induction h with
  | fn s ih => simp [step?, step_test s, ih]
  | arg v s ih => simp [step?, value_test v, step_test s, ih]
  | apply v => cases v <;> rfl
  | cond s ih => cases s <;> simp_all [step?]
  | yes => rfl
  | no => rfl

theorem deterministic (h : Step t u) (k : Step t v) : u = v :=
  Option.some.inj ((step_exec h).symm.trans (step_exec k))

end AllYouNeedIsLean.STLC

namespace AllYouNeedIsLean.STLC
open Term

theorem of_isVal (e : isVal t = true) : Value t := by
  cases t <;> simp [isVal] at e <;> constructor

theorem step_sound (h : step? t = some u) : Step t u := by
  induction t generalizing u with
  | var | lit | lam => contradiction
  | app f x ihf ihx =>
    simp only [step?] at h
    split at h
    · rename_i hf
      split at h
      · rename_i hx
        split at h <;> try contradiction
        cases h
        exact .apply (of_isVal hx)
      · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .arg (of_isVal hf) (ihx hy)
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .fn (ihf hy)
  | branch c l r ih _ _ =>
    simp only [step?] at h
    split at h
    · cases h; exact .yes
    · cases h; exact .no
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .cond (ih hy)

end AllYouNeedIsLean.STLC
