import AllYouNeedIsLean.Core

namespace AllYouNeedIsLean
open STLC Core

/-- Exhaustion is not a value. Fuel counts transitions, including zero for literals. -/
def runSource : Nat → Term → Option Term
  | 0, t => if isVal t then some t else none
  | n+1, t => match step? t with
    | some u => runSource n u
    | none => if isVal t then some t else none

def runCore : Nat → Tree → Option Tree
  | 0, x => if value x then some x else none
  | n+1, x => match next? x with
    | some y => runCore n y
    | none => if value x then some x else none

theorem run_correspondence (n : Nat) (t : Term) :
    runCore n (encode t) = (runSource n t).map encode := by
  induction n generalizing t with
  | zero => simp [runCore, runSource, value_encode]
  | succ n ih =>
    rw [runCore, runSource, next_encode, value_encode]
    cases step? t with
    | some u => exact ih u
    | none => simp

theorem run_sound (h : runSource n t = some v) : Steps t v ∧ Value v := by
  induction n generalizing t with
  | zero =>
    simp only [runSource] at h
    split at h <;> try contradiction
    cases h; exact ⟨.refl, of_isVal (by assumption)⟩
  | succ n ih =>
    simp only [runSource] at h
    split at h
    · rename_i u e
      exact ⟨.more (step_sound e) (ih h).1, (ih h).2⟩
    · split at h <;> try contradiction
      cases h; exact ⟨.refl, of_isVal (by assumption)⟩

theorem certify {n : Nat} {t v : Term} {x : Tree}
    (hex : encode t = x) (h : runCore n x = some (encode v)) :
    Steps t v ∧ Value v ∧ Reach x (encode v) := by
  subst x
  rw [run_correspondence, Option.map_eq_some_iff] at h
  obtain ⟨u, hu, e⟩ := h
  cases inj e
  obtain ⟨s, hv⟩ := run_sound hu
  exact ⟨s, hv, forward s⟩

end AllYouNeedIsLean
