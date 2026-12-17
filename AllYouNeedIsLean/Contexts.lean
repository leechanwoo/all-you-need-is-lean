import AllYouNeedIsLean.Finite
namespace AllYouNeedIsLean.Laws
open STLC Core Term
variable {Γ : Ctx} {A : Ty} {t u : Term}

def Same (Γ : Ctx) (A : Ty) (t u : Term) := ∀ ρ, denote Γ ρ t A = denote Γ ρ u A

def Contextual (Γ : Ctx) (A : Ty) (t u : Term) :=
  ∀ c, Typed (A::Γ) c .bool → ∀ σ, Fits Γ [] σ → ∀ b,
    Steps (sub σ (beta c t)) (lit b) ↔ Steps (sub σ (beta c u)) (lit b)

def insertTree (c x : Tree) := replace (push x Tree.slot) c
def ContextTree (Γ : Ctx) (A : Ty) (x y : Tree) :=
  ∀ c, check (A::Γ) c = some .bool → ∀ σ, Fits Γ [] σ → ∀ b : Bool,
    Reach (replace (encode ∘ σ) (insertTree c x)) (.atom (if b then 1 else 0)) ↔
    Reach (replace (encode ∘ σ) (insertTree c y)) (.atom (if b then 1 else 0))

theorem plug_tree (c t : Term) (σ : Sub) (b : Bool) :
    Reach (replace (encode ∘ σ) (insertTree (encode c) (encode t))) (.atom (if b then 1 else 0)) ↔
    Steps (sub σ (beta c t)) (lit b) := by
  rw [insertTree,beta_encode,replace_encode]
  exact steps_iff (u := lit b)

theorem contextual_iff : ContextTree Γ A (encode t) (encode u) ↔ Contextual Γ A t u := by
  constructor
  · intro h c hc σ hs b
    rw [← plug_tree,← plug_tree]
    exact h _ (type_iff.mpr hc) σ hs b
  · intro h x hx σ hs b
    obtain ⟨c,rfl,hc,_⟩ := image hx
    rw [plug_tree,plug_tree]
    exact h c hc σ hs b

theorem realize (Γ : Ctx) (ρ : Env) : ∃ σ, Fits Γ [] σ ∧
    ∀ i T, Γ[i]? = some T → closed (σ i) T = ρ i T := by
  induction Γ generalizing ρ with
  | nil => exact ⟨var,by simp [Fits],by simp⟩
  | cons A Γ ih =>
    obtain ⟨x,h,e⟩ := (definable A).1 [] (ρ 0 A)
    obtain ⟨σ,k,g⟩ := ih (fun i => ρ (i+1))
    refine ⟨cons x σ,?_,?_⟩
    · intro i T hi
      cases i with
      | zero => simp at hi; subst T; exact h
      | succ i => exact k i T (by simpa using hi)
    · intro i T hi
      cases i with
      | zero => simp at hi; subst T; exact e _
      | succ i => exact g i T (by simpa using hi)

theorem observe (h : Typed Γ t A) (hc : Typed (A::Γ) c .bool) (hs : Fits Γ [] σ)
    (ρ : Env) (eq : ∀ i T, Γ[i]? = some T → closed (σ i) T = ρ i T) (b : Bool) :
    Steps (sub σ (beta c t)) (lit b) ↔ denote (A::Γ) (extend ρ A (denote Γ ρ t A)) c .bool = b := by
  have ht : Typed Γ (beta c t) .bool := sub_typed hc _ (plug_ok h)
  rw [bool_agreement (sub_typed ht _ hs),closed,den_sub ht σ ρ _ hs eq,plug_den hc h]

theorem full (ht : Typed Γ t A) (hu : Typed Γ u A) : Contextual Γ A t u ↔ Same Γ A t u := by
  constructor
  · intro h ρ
    obtain ⟨σ,hs,eq⟩ := realize Γ ρ
    obtain ⟨c,hc,e⟩ := (definable A).2 (A::Γ) (var 0) (.var rfl) (denote Γ ρ t A)
    have test (d : El A) : denote (A::Γ) (extend ρ A d) c .bool = true ↔ d = denote Γ ρ t A := by
      rw [e,denote]; simp [extend]
    have a := h c hc σ hs true
    rw [observe ht hc hs ρ eq,observe hu hc hs ρ eq,test,test] at a
    exact (a.mp rfl).symm
  · intro h c hc σ hs b
    let ρ : Env := fun i T => closed (σ i) T
    have eq : ∀ i T, Γ[i]? = some T → closed (σ i) T = ρ i T := fun _ _ _ => rfl
    rw [observe ht hc hs ρ eq,observe hu hc hs ρ eq,h ρ]

theorem syntax_counterexample :
    Contextual [] .bool (lit true) (branch (lit true) (lit true) (lit false)) ∧
    encode (lit true) ≠ encode (branch (lit true) (lit true) (lit false)) :=
  ⟨(full .lit (.branch .lit .lit .lit)).mpr (fun _ => rfl),by intro h; cases h⟩
end AllYouNeedIsLean.Laws
