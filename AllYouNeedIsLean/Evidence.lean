import AllYouNeedIsLean.Paths
import AllYouNeedIsLean.Meaning

namespace AllYouNeedIsLean.Laws
open STLC Core Term

-- Every node carries the conclusion. Premises are ordered, including
-- value premises. No quotient on proof data.
inductive Judgment (α : Type) where
  | typing (Γ : Ctx) (t : α) (A : Ty)
  | reduces (t u : α)
  | val (t : α)

inductive Proof (α : Type) where
  | leaf (j : Judgment α)
  | one (j : Judgment α) (p : Proof α)
  | two (j : Judgment α) (p q : Proof α)
  | three (j : Judgment α) (p q r : Proof α)

open Proof Judgment
def Judgment.map (f : α → β) : Judgment α → Judgment β
  | typing Γ t A => typing Γ (f t) A
  | reduces t u => reduces (f t) (f u)
  | val t => val (f t)

def Proof.map (f : α → β) : Proof α → Proof β
  | leaf j => leaf (j.map f)
  | one j p => one (j.map f) (p.map f)
  | two j p q => two (j.map f) (p.map f) (q.map f)
  | three j p q r => three (j.map f) (p.map f) (q.map f) (r.map f)

inductive Derives : Proof Term → Judgment Term → Prop where
  | var : Γ[i]? = some A → Derives (leaf (.typing Γ (.var i) A)) (.typing Γ (.var i) A)
  | lit : Derives (leaf (.typing Γ (.lit b) .bool)) (.typing Γ (.lit b) .bool)
  | lam : Derives p (.typing (A::Γ) t B) →
      Derives (one (.typing Γ (.lam A t) (.arr A B)) p) (.typing Γ (.lam A t) (.arr A B))
  | app : Derives p (.typing Γ f (.arr A B)) → Derives q (.typing Γ x A) →
      Derives (two (.typing Γ (.app f x) B) p q) (.typing Γ (.app f x) B)
  | branch : Derives p (.typing Γ c .bool) → Derives q (.typing Γ l A) → Derives r (.typing Γ u A) →
      Derives (three (.typing Γ (.branch c l u) A) p q r) (.typing Γ (.branch c l u) A)
  | bool : Derives (leaf (.val (.lit b))) (.val (.lit b))
  | funVal : Derives (leaf (.val (.lam A t))) (.val (.lam A t))
  | fn : Derives p (.reduces f g) →
      Derives (one (.reduces (.app f x) (.app g x)) p) (.reduces (.app f x) (.app g x))
  | arg : Derives p (.val f) → Derives q (.reduces x y) →
      Derives (two (.reduces (.app f x) (.app f y)) p q) (.reduces (.app f x) (.app f y))
  | apply : Derives p (.val x) →
      Derives (one (.reduces (.app (.lam A t) x) (beta t x)) p) (.reduces (.app (.lam A t) x) (beta t x))
  | cond : Derives p (.reduces c d) →
      Derives (one (.reduces (.branch c l r) (.branch d l r)) p) (.reduces (.branch c l r) (.branch d l r))
  | yes : Derives (leaf (.reduces (.branch (.lit true) l r) l)) (.reduces (.branch (.lit true) l r) l)
  | no : Derives (leaf (.reduces (.branch (.lit false) l r) r)) (.reduces (.branch (.lit false) l r) r)

def Holds : Judgment Term → Prop
  | typing Γ t A => Typed Γ t A
  | reduces t u => Step t u
  | val t => Value t

def Checks : Judgment Tree → Prop
  | typing Γ x A => check Γ x = some A
  | reduces x y => Edge x y
  | val x => value x = true

inductive Checked : Proof Tree → Prop where
  | leaf : Checks j → Checked (leaf j)
  | one : Checks j → Checked p → Checked (one j p)
  | two : Checks j → Checked p → Checked q → Checked (two j p q)
  | three : Checks j → Checked p → Checked q → Checked r → Checked (three j p q r)

theorem derive (h : Derives p j) : Holds j := by
  induction h <;> simp only [Holds] at * <;> constructor <;> assumption

theorem evidence_type (h : Typed Γ t A) : ∃ p, Derives p (.typing Γ t A) := by
  induction h with
  | var e => exact ⟨_,.var e⟩
  | lit => exact ⟨_,.lit⟩
  | lam _ i => obtain ⟨_,a⟩ := i; exact ⟨_,.lam a⟩
  | app _ _ i j => obtain ⟨_,a⟩ := i; obtain ⟨_,b⟩ := j; exact ⟨_,.app a b⟩
  | branch _ _ _ i j k =>
    obtain ⟨_,a⟩ := i; obtain ⟨_,b⟩ := j; obtain ⟨_,c⟩ := k
    exact ⟨_,.branch a b c⟩

theorem evidence_val (h : Value t) : ∃ p, Derives p (.val t) := by
  cases h
  · exact ⟨_,.bool⟩
  · exact ⟨_,.funVal⟩

theorem evidence_step (h : Step t u) : ∃ p, Derives p (.reduces t u) := by
  induction h with
  | fn _ i => obtain ⟨_,a⟩ := i; exact ⟨_,.fn a⟩
  | arg v _ i => obtain ⟨_,a⟩ := evidence_val v; obtain ⟨_,b⟩ := i; exact ⟨_,.arg a b⟩
  | apply v => obtain ⟨_,a⟩ := evidence_val v; exact ⟨_,.apply a⟩
  | cond _ i => obtain ⟨_,a⟩ := i; exact ⟨_,.cond a⟩
  | yes => exact ⟨_,.yes⟩
  | no => exact ⟨_,.no⟩

theorem checks_map (h : Derives p j) : Checks (j.map encode) := by
  have a := derive h
  cases j with
  | typing => exact type_iff.mpr a
  | reduces => exact bisim.mpr a
  | val => exact (terminal _).1.mpr a

theorem preserve_rules (h : Derives p j) : Checked (p.map encode) := by
  have a := checks_map h
  induction h <;> constructor <;> first | assumption | apply_assumption <;> apply checks_map <;> assumption

def back (x : Tree) := (decode x).getD (lit false)
theorem proof_inverse (p : Proof Term) : (p.map encode).map back = p := by
  have h (j : Judgment Term) : (j.map encode).map back = j := by
    cases j <;> simp [Judgment.map,back]
  induction p <;> simp [Proof.map, *]

def ProfileProof (q : Proof Tree) (k : Judgment Tree) :=
  ∃ p j, Derives p j ∧ p.map encode = q ∧ j.map encode = k

theorem evidence_inverse (h : ProfileProof q k) :
    Checked q ∧ Derives (q.map back) (k.map back) ∧ (q.map back).map encode = q := by
  obtain ⟨p,j,h,rfl,rfl⟩ := h
  have e : (j.map encode).map back = j := by cases j <;> simp [Judgment.map,back]
  rw [proof_inverse,e]
  exact ⟨preserve_rules h,h,rfl⟩

structure Morphism (Γ Δ : Ctx) where
  index : Ren
  typed : ∀ i T, Γ[i]? = some T → Δ[index i]? = some T

structure Sentence (Γ : Ctx) where
  A : Ty
  lhs : Term
  rhs : Term
  left : Typed Γ lhs A
  right : Typed Γ rhs A

def sen (f : Morphism Γ Δ) (s : Sentence Γ) : Sentence Δ :=
  ⟨s.A,ren f.index s.lhs,ren f.index s.rhs,rename_typed s.left _ f.typed,rename_typed s.right _ f.typed⟩

def reduct (f : Morphism Γ Δ) (ρ : Env) : Env := fun i => ρ (f.index i)
def sat (ρ : Env) (s : Sentence Γ) := denote Γ ρ s.lhs s.A = denote Γ ρ s.rhs s.A

theorem satisfaction (f : Morphism Γ Δ) (s : Sentence Γ) (ρ : Env) :
    sat ρ (sen f s) ↔ sat (reduct f ρ) s := by
  simp only [sat,sen]
  rw [den_ren s.left _ (reduct f ρ) ρ f.typed (fun _ _ _ _ => rfl),
    den_ren s.right _ (reduct f ρ) ρ f.typed (fun _ _ _ _ => rfl)]
end AllYouNeedIsLean.Laws
