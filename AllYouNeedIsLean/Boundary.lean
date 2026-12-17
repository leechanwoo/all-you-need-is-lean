import AllYouNeedIsLean.Certificate

namespace AllYouNeedIsLean.Certificate
open Codec Surface STLC Core

-- Keep command boundaries, quotation, comments and declaration punctuation.
-- Compare syntax byte-for-byte after erasing the object-language fields.
def mark (b : UInt8) : Bool :=
  decide (b = 10 ∨ b = 13 ∨ b = 35 ∨ b = 34 ∨ b = 39 ∨ b = 59 ∨ b = 58 ∨
    b = 61 ∨ b = 45 ∨ b = 47 ∨ b = 96 ∨ b = 64 ∨ b = 123 ∨ b = 125)
def skeleton (s : String) := (bytes s).filter mark

theorem split_marks (s t : String) : skeleton (s ++ t) = skeleton s ++ skeleton t := by
  rw [skeleton,bytes_append,List.filter_append]; rfl

theorem numeric (d : Digits a flag w n) : w.filter mark = [] := by
  induction d with
  | endNum => rfl
  | sep _ ih => exact ih
  | digit lo hi _ ih =>
    rename_i c _
    have f : mark c = false := by
      apply decide_eq_false
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
        first | revert lo; decide | revert hi; decide
    rw [List.filter_cons,f]; exact ih

theorem type_safe (h : TypeForm s a) : skeleton s = [] := by
  induction h with
  | bool => rfl
  | arr _ _ i j => simp only [split_marks,i,j]; rfl

theorem term_safe (h : TermForm s t) : skeleton s = [] := by
  induction h with
  | yes | no => rfl
  | var d =>
    have a : skeleton _ = [] := numeric d
    simp only [split_marks,a]; rfl
  | lam a _ i => simp only [split_marks,type_safe a,i]; rfl
  | _ => simp only [split_marks, *] <;> rfl

theorem tree_safe (h : TreeForm s x) : skeleton s = [] := by
  induction h with
  | atom d | slot d =>
    have a : skeleton _ = [] := numeric d
    simp only [split_marks,a]; rfl
  | _ => simp only [split_marks, *] <;> rfl

def punctuation := skeleton (render (.lit true) (.atom 1) (.lit true) .bool 0)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem no_insertion (h : File o t x v A n) : skeleton o = punctuation := by
  cases h with
  | mk a b c d e =>
    have z : skeleton _ = [] := numeric e
    simp only [split_marks,term_safe a,tree_safe b,term_safe c,type_safe d,z]
    rfl
end AllYouNeedIsLean.Certificate
