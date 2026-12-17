import AllYouNeedIsLean.Contexts
import AllYouNeedIsLean.TreeRules

namespace AllYouNeedIsLean.Laws
open STLC Core

-- Correspondence for infinite streams does not require a typing hypothesis.
theorem streams (t : Term) (q : Nat → Tree) :
    (q 0 = encode t ∧ ∀ n, Edge (q n) (q (n+1))) ↔
    ∃ p : Nat → Term, p 0 = t ∧ (∀ n, Step (p n) (p (n+1))) ∧
      encode ∘ p = q ∧ ∀ r, encode ∘ r = q → r = p := by
  constructor
  · rintro ⟨start,s⟩
    have e : encode ∘ (back ∘ q) = q := by
      funext n
      simp only [Function.comp_apply]
      induction n with
      | zero => rw [start,back_encode]
      | succ n i =>
        have h := s n
        rw [← i] at h
        obtain ⟨u,_,k⟩ := (step_iff _ _).mp h
        rw [← k,back_encode]
    refine ⟨back ∘ q,by simp [start,back_encode],?_,e,?_⟩
    · intro n
      apply bisim.mp
      exact (congrArg₂Edge (congrFun e n) (congrFun e (n+1))).mpr (s n)
    · intro r h
      exact funext fun n => inj (congrFun (h.trans e.symm) n)
  · rintro ⟨p,start,s,rfl,_⟩
    exact ⟨congrArg encode start,fun n => bisim.mpr (s n)⟩
where
  congrArg₂Edge {a b c d : Tree} (h : a = b) (k : c = d) : Edge a c ↔ Edge b d := by rw [h,k]

-- Core clients may choose any closing assignment of represented trees.
-- Entries outside the context have no typing restriction.
def Closing (Γ : Ctx) (τ : Nat → Tree) :=
  (∀ i, ∃ t, decode (τ i) = some t) ∧ ∀ i A, Γ[i]? = some A → check [] (τ i) = some A

theorem closing_iff (Γ : Ctx) (τ : Nat → Tree) :
    Closing Γ τ ↔ ∃ σ, Fits Γ [] σ ∧ encode ∘ σ = τ := by
  constructor
  · rintro ⟨dom,h⟩
    have k : encode ∘ (back ∘ τ) = τ := by
      funext i
      obtain ⟨t,e⟩ := dom i
      simp only [Function.comp_apply,← Core.reverse e,back_encode]
    refine ⟨_,?_,k⟩
    intro i A e
    apply type_iff.mp
    exact (congrArg (check []) (congrFun k i)).trans (h i A e)
  · rintro ⟨σ,h,rfl⟩
    exact ⟨fun i => ⟨_,roundtrip _⟩,fun i A e => type_iff.mpr (h i A e)⟩

def CoreContext (Γ : Ctx) (A : Ty) (x y : Tree) :=
  ∀ c, check (A::Γ) c = some .bool → ∀ τ, Closing Γ τ → ∀ b : Bool,
    Reach (replace τ (insertTree c x)) (.atom (if b then 1 else 0)) ↔
    Reach (replace τ (insertTree c y)) (.atom (if b then 1 else 0))

theorem all_contexts : CoreContext Γ A x y ↔ ContextTree Γ A x y := by
  constructor
  · exact fun h c e σ a => h c e _ ((closing_iff ..).mpr ⟨σ,a,rfl⟩)
  · intro h c e τ a
    obtain ⟨σ,b,rfl⟩ := (closing_iff ..).mp a
    exact h c e σ b

theorem full_core (ht : Typed Γ t A) (hu : Typed Γ u A) :
    CoreContext Γ A (encode t) (encode u) ↔ Same Γ A t u :=
  all_contexts.trans (contextual_iff.trans (full ht hu))

theorem derive_iff : TreeRule q k ↔ ProfileProof q k := by
  constructor
  · intro h
    exact ⟨_,_,rules_reverse h,rule_roundtrip h⟩
  · rintro ⟨p,j,h,rfl,rfl⟩
    exact rules_forward h
end AllYouNeedIsLean.Laws
