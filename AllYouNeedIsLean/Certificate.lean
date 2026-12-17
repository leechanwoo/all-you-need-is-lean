import AllYouNeedIsLean.Reader
import AllYouNeedIsLean.Evidence

open AllYouNeedIsLean AllYouNeedIsLean.STLC AllYouNeedIsLean.Core
namespace Generated
-- Elaborate the fixed names under the same opens as the emitted module.
theorem _root_.AllYouNeedIsLean.imports_fixed :
    [
    ``Term, ``Tree, ``Typed, ``sound,
    ``decode, ``some, ``Steps, ``Value,
    ``Reach, ``encode, ``certify, ``runCore,
    ``Codec.showTerm, ``Ty.bool, ``Ty.arr, ``Term.var,
    ``Term.lit, ``Term.lam, ``Term.app, ``Term.branch,
    ``Tree.atom, ``Tree.slot, ``Tree.binder, ``Tree.pair,
    ``Tree.select, ``Option.bind, ``Option.map, ``Option.getD,
    ``Bool.true, ``Bool.false, ``Eq.refl, ``And,
    ``Eq, ``List.nil] =
    [
    `AllYouNeedIsLean.STLC.Term, `AllYouNeedIsLean.Core.Tree, `AllYouNeedIsLean.STLC.Typed, `AllYouNeedIsLean.STLC.sound,
    `AllYouNeedIsLean.Core.decode, `Option.some, `AllYouNeedIsLean.STLC.Steps, `AllYouNeedIsLean.STLC.Value,
    `AllYouNeedIsLean.Core.Reach, `AllYouNeedIsLean.Core.encode, `AllYouNeedIsLean.certify, `AllYouNeedIsLean.runCore,
    `AllYouNeedIsLean.Codec.showTerm, `AllYouNeedIsLean.STLC.Ty.bool, `AllYouNeedIsLean.STLC.Ty.arr, `AllYouNeedIsLean.STLC.Term.var,
    `AllYouNeedIsLean.STLC.Term.lit, `AllYouNeedIsLean.STLC.Term.lam, `AllYouNeedIsLean.STLC.Term.app, `AllYouNeedIsLean.STLC.Term.branch,
    `AllYouNeedIsLean.Core.Tree.atom, `AllYouNeedIsLean.Core.Tree.slot, `AllYouNeedIsLean.Core.Tree.binder, `AllYouNeedIsLean.Core.Tree.pair,
    `AllYouNeedIsLean.Core.Tree.select, `Option.bind, `Option.map, `Option.getD,
    `Bool.true, `Bool.false, `Eq.refl, `And,
    `Eq, `List.nil] := rfl
end Generated

namespace AllYouNeedIsLean.Certificate
open Codec Surface Laws

-- Closed constructor conversion. The rules below are specialized to the
-- four redex shapes at the four rfl sites. No arbitrary equality rule.
inductive Reify : Term → Tree → Prop where
  | lit0 : Reify (.lit false) (.atom 0)
  | lit1 : Reify (.lit true) (.atom 1)
  | slot : Reify (.var i) (.slot i)
  | binder : Reify t x → Reify (.lam A t) (.binder (pack A) x)
  | pair : Reify f x → Reify t y → Reify (.app f t) (.pair x y)
  | select : Reify c x → Reify l y → Reify r z → Reify (.branch c l r) (.select x y z)

theorem reify (t : Term) : Reify t (encode t) := by
  induction t with
  | lit b => cases b; exact .lit0; exact .lit1
  | var => exact .slot
  | lam _ _ i => exact .binder i
  | app _ _ i j => exact .pair i j
  | branch _ _ _ i j k => exact .select i j k

theorem reify_nf (h : Reify t x) : encode t = x ∧ decode x = some t := by
  induction h <;> simp_all [encode,decode]

inductive Execute : Nat → Tree → Tree → Prop where
  | done : value x = true → Execute 0 x x
  | halt : next? x = none → value x = true → Execute (n+1) x x
  | next : next? x = some y → Execute n y z → Execute (n+1) x z

theorem execute_nf (h : Execute n x y) : runCore n x = some y := by
  induction h with
  | done v => rw [runCore,v]; rfl
  | halt e v => rw [runCore,e]; simp [v]
  | next e _ i => rw [runCore,e]; exact i

theorem execute (e : Exact n t v) (hv : Value v) : Execute n (encode t) (encode v) := by
  induction e with
  | refl => exact .done ((terminal _).1.mpr hv)
  | step s _ i => exact .next (bisim.mpr s) (i hv)

theorem execute_within (h : Within n t v) : Execute n (encode t) (encode v) := by
  induction h with
  | @stop v n hv =>
    have a := (terminal v).1.mpr hv
    cases n with
    | zero => exact .done a
    | succ n => exact .halt ((terminal v).2.mpr (normal hv)) a
  | step s _ i => exact .next (bisim.mpr s) i

inductive Goal where
  | infer (t : Term) (A : Ty)
  | recover (x : Tree) (t : Term)
  | compile (t : Term) (x : Tree)
  | evaluate (n : Nat) (x : Tree) (v : Term)

def Goal.prop : Goal → Prop
  | .infer t A => inferTy [] t = some A
  | .recover x t => decode x = some t
  | .compile t x => encode t = x
  | .evaluate n x v => runCore n x = some (encode v)

inductive Convertible : Goal → Prop where
  | infer : Derives p (.typing [] t A) → Convertible (.infer t A)
  | recover : Reify t x → Convertible (.recover x t)
  | compile : Reify t x → Convertible (.compile t x)
  | evaluate : Execute n x y → Reify v y → Convertible (.evaluate n x v)

theorem conversion (h : Convertible g) : g.prop := by
  cases h with
  | infer d => exact complete (derive d)
  | recover r => exact (reify_nf r).2
  | compile r => exact (reify_nf r).1
  | evaluate e r => exact (execute_nf e).trans (congrArg some (reify_nf r).1.symm)

-- Ground fragment after unfolding original/program/result. Literal
-- constructor data have no variable, theorem or opaque-expression case.
inductive Ground where
  | typeOf (t : Term)
  | typeLit (A : Ty)
  | decodeTree (x : Tree)
  | termLit (t : Term)
  | encodeTerm (t : Term)
  | treeLit (x : Tree)
  | run (n : Nat) (x : Tree)
  | result (v : Term)

inductive NF where
  | type (A : Ty)
  | term (t : Term)
  | tree (x : Tree)
  | someTree (x : Tree)

inductive Reduces : Ground → NF → Prop where
  | typeLit : Reduces (.typeLit A) (.type A)
  | termLit : Reduces (.termLit t) (.term t)
  | treeLit : Reduces (.treeLit x) (.tree x)
  | infer : Derives d (.typing [] t A) → Reduces (.typeOf t) (.type A)
  | decode : Reify t x → Reduces (.decodeTree x) (.term t)
  | encode : Reify t x → Reduces (.encodeTerm t) (.tree x)
  | compute : Execute n x y → Reduces (.run n x) (.someTree y)
  | some : Reify v y → Reduces (.result v) (.someTree y)

def sides : Goal → Ground × Ground
  | .infer t A => (.typeOf t,.typeLit A)
  | .recover x t => (.decodeTree x,.termLit t)
  | .compile t x => (.encodeTerm t,.treeLit x)
  | .evaluate n x v => (.run n x,.result v)

def DefEq (g : Goal) :=
  ∃ a, Reduces (sides g).1 a ∧ Reduces (sides g).2 a

theorem common_nf (g : Goal) : Convertible g ↔ DefEq g := by
  constructor
  · intro h
    cases h with
    | infer d => exact ⟨_,.infer d,.typeLit⟩
    | recover r => exact ⟨_,.decode r,.termLit⟩
    | compile r => exact ⟨_,.encode r,.treeLit⟩
    | evaluate e r => exact ⟨_,.compute e,.some r⟩
  · rintro ⟨a,l,r⟩
    cases g <;> simp only [sides] at l r <;> cases l <;> cases r <;> constructor <;> assumption

inductive Body where
  | soundRfl | refl | certifyRflRfl (n : Nat)

-- Instantiation of the two imported theorem signatures, with each
-- reflexivity premise checked separately at its expected type.
inductive HasType : Body → Prop → Prop where
  | typed : Convertible (.infer t A) → HasType .soundRfl (Typed [] t A)
  | recovered : Convertible (.recover x t) → HasType .refl (decode x = some t)
  | verified : Convertible (.compile t x) → Convertible (.evaluate n x v) →
      HasType (.certifyRflRfl n) (Steps t v ∧ Value v ∧ Reach x (encode v))

theorem elaborate (h : HasType body P) : P := by
  cases h with
  | typed c => exact @sound [] _ _ (conversion c)
  | recovered c => exact conversion c
  | verified a b => exact @certify _ _ _ _ (conversion a) (conversion b)

inductive Local where
  | original | program | result | typed | recovered | verified
  deriving DecidableEq

def deps : Local → List Local
  | .typed => [.original]
  | .recovered => [.program,.original]
  | .verified => [.original,.result,.program]
  | _ => []

def ordered (scope : List Local) : List Local → Bool
  | [] => scope.contains .program
  | d::ds => !(scope.contains d) && (deps d).all scope.contains && ordered (d::scope) ds

def declarations : List Local := [.original,.program,.result,.typed,.recovered,.verified]
theorem scope_ok : ordered [] declarations = true := by decide

def display (x : Tree) (n : Nat) : String :=
  (((runCore n x).bind decode).map Codec.showTerm).getD "no result"

structure Accepts (o : String) (t : Term) (x : Tree) (v : Term) (A : Ty) (n : Nat) : Prop where
  grammar : File o t x v A n
  order : ordered [] declarations = true
  typeProof : HasType .soundRfl (Typed [] t A)
  inverseProof : HasType .refl (decode x = some t)
  executionProof : HasType (.certifyRflRfl n) (Steps t v ∧ Value v ∧ Reach x (encode v))
  rflSites : DefEq (.infer t A) ∧ DefEq (.recover x t) ∧ DefEq (.compile t x) ∧ DefEq (.evaluate n x v)
  eval : display x n = showTerm v

theorem checked_file (ht : Typed [] t A) (w : Within n t v)
    (file : File o t (encode t) v A n) : Accepts o t (encode t) v A n := by
  obtain ⟨d,h⟩ := evidence_type ht
  have a := execute_within w
  refine ⟨file,scope_ok,.typed (.infer h),.recovered (.recover (reify _)),
    .verified (.compile (reify _)) (.evaluate a (reify _)),
    ⟨(common_nf _).mp (.infer h),(common_nf _).mp (.recover (reify _)),
      (common_nf _).mp (.compile (reify _)),(common_nf _).mp (.evaluate a (reify _))⟩,?_⟩
  simp [display,execute_nf a]

theorem accepted (p : Output s o t A v n) : Accepts o t (encode t) v A n :=
  checked_file p.typed p.cost.1 p.form

theorem checked_bounded (h : translate "lean" s n = .ok o) :
    ∃ t A v, Text TermG s t ∧ Accepts o t (encode t) v A n := by
  obtain ⟨t,A,v,src,ht,w,rfl⟩ := translate_iff.mp h
  exact ⟨_,_,_,src,checked_file ht w (file_form ..)⟩

theorem verified : VerifiedTranslation Total.compile Reader.recover Accepts where
  domain _ := Total.total_iff
  accurate _ _ h := by
    obtain ⟨t,A,v,n,p,rfl⟩ := Total.compile_correct h
    exact ⟨_,_,_,_,p,accepted p,Reader.read_render p.typed p.cost.1 (.inl rfl)⟩
  inverse _ _ _ := Reader.inverse
  semantics _ _ _ src ht := by
    obtain ⟨n,v,_,h,p⟩ := Total.compile_valid src ht
    exact ⟨_,_,_,h,p,Reader.read_render ht p.cost.1 (.inl rfl)⟩
  unique _ _ _ _ _ _ _ _ _ _ _ := Reader.unique
end AllYouNeedIsLean.Certificate
