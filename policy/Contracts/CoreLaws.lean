import AllYouNeedIsLean.Core

namespace AllYouNeedIsLean.Policy
open STLC Core

-- C2. The source and target observe a fixed Boolean alphabet.
theorem sourceMeaning (t : Term) (b : Bool) : evalS t b ↔ Steps t (.lit b) := Iff.rfl
theorem targetMeaning (x : Tree) (b : Bool) :
    evalT x b ↔ Reach x (.atom (if b then 1 else 0)) := Iff.rfl

theorem observation (t : Term) (b : Bool) : evalT (encode t) b ↔ evalS t b :=
  steps_iff

theorem exactImage : ∀ (t : Term) (b : Bool),
    evalT (encode t) b ↔ ∃ c : Bool, evalS t c ∧ c = b := exact_results

end AllYouNeedIsLean.Policy
