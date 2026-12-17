import AllYouNeedIsLean.Binding
namespace AllYouNeedIsLean.Laws
open STLC Core Term
variable {Γ Δ : Ctx} {t u : Term} {A B : Ty}

theorem app_den (hx : Typed Γ x A) (ρ : Env) (f : Term) (B : Ty) :
    denote Γ ρ (app f x) B = denote Γ ρ f (.arr A B) (denote Γ ρ x A) := by
  rw [denote,complete hx]

theorem den_ren (h : Typed Γ t A) (r : Ren) (ρ η : Env)
    (ok : ∀ i T, Γ[i]? = some T → Δ[r i]? = some T)
    (eq : ∀ i T, Free t i → Γ[i]? = some T → η (r i) T = ρ i T) :
    denote Δ η (ren r t) A = denote Γ ρ t A := by
  induction h generalizing Δ r ρ η with
  | var e => exact eq _ _ rfl e
  | lit => rfl
  | app _ hx i j =>
    rw [ren,app_den hx,app_den (rename_typed hx r ok),i r ρ η ok (fun k T e => eq k T (.inl e)),
      j r ρ η ok (fun k T e => eq k T (.inr e))]
  | branch _ _ _ i j k =>
    rw [ren,denote,denote,i r ρ η ok (fun a T e => eq a T (.inl e)),
      j r ρ η ok (fun a T e => eq a T (.inr (.inl e))),
      k r ρ η ok (fun a T e => eq a T (.inr (.inr e)))]
  | lam _ ih =>
    rw [ren,denote,denote]
    funext x
    apply ih
    · intro i T e; cases i with
      | zero => exact e
      | succ i => simpa [liftR] using ok i T (by simpa using e)
    · intro i T f e; cases i with
      | zero => rfl
      | succ i => exact eq i T f (by simpa using e)

theorem ren_id (t : Term) : ren id t = t := by
  have l : liftR id = id := by funext i; cases i <;> rfl
  induction t <;> simp [ren, *]

theorem local_env (h : Typed Γ t A) (ρ η : Env)
    (eq : ∀ i T, Free t i → Γ[i]? = some T → η i T = ρ i T) :
    denote Γ η t A = denote Γ ρ t A := by
  simpa only [ren_id] using den_ren (Δ := Γ) h id ρ η (fun _ _ e => e) eq

theorem den_sub (h : Typed Γ t A) (σ : Sub) (ρ η : Env) (ok : Fits Γ Δ σ)
    (eq : ∀ i T, Γ[i]? = some T → denote Δ η (σ i) T = ρ i T) :
    denote Δ η (sub σ t) A = denote Γ ρ t A := by
  induction h generalizing Δ σ ρ η with
  | var e => exact eq _ _ e
  | lit => rfl
  | app _ hx i j =>
    rw [sub,app_den hx,app_den (sub_typed hx σ ok),i σ ρ η ok eq,j σ ρ η ok eq]
  | branch _ _ _ i j k =>
    rw [sub,denote,denote,i σ ρ η ok eq,j σ ρ η ok eq,k σ ρ η ok eq]
  | lam _ ih =>
    rw [sub,denote,denote]
    funext x
    apply ih
    · intro i T e; cases i with
      | zero => exact .var e
      | succ i => exact rename_typed (ok i T (by simpa using e)) Nat.succ (fun j U g => by simpa using g)
    · intro i T e; cases i with
      | zero => rfl
      | succ i =>
        have g : _ := eq i T (by simpa using e)
        simp only [liftS,cons,extend]
        rw [← g]
        exact den_ren (ok i T (by simpa using e)) Nat.succ _ _
          (fun _ _ a => by simpa using a) (fun _ _ _ _ => rfl)

theorem plug_ok (h : Typed Γ x A) : Fits (A::Γ) Γ (cons x var) := by
  intro i T e
  cases i with
  | zero => simp at e; subst T; exact h
  | succ i => exact .var (by simpa using e)

theorem plug_den (h : Typed (A::Γ) t B) (hx : Typed Γ x A) (ρ : Env) :
    denote Γ ρ (beta t x) B = denote (A::Γ) (extend ρ A (denote Γ ρ x A)) t B := by
  apply den_sub h _ _ _ (plug_ok hx)
  intro i T e
  cases i with
  | zero => simp at e; subst T; simp [cons,extend]
  | succ i => rfl

theorem den_step (s : Step t u) (h : Typed Γ t A) (ρ : Env) :
    denote Γ ρ t A = denote Γ ρ u A := by
  induction s generalizing A with
  | fn _ i => cases h with | app f x => rw [app_den x,app_den x,i f]
  | arg _ s i => cases h with | app f x => rw [app_den x,app_den (preservation s x),i x]
  | apply =>
    cases h with
    | app f x => cases f with
      | lam b => rw [app_den x,plug_den b x]; rfl
  | cond _ i => cases h with | branch c _ _ => rw [denote,denote,i c]
  | yes => rfl
  | no => rfl

def interp (Γ : Ctx) (ρ : Env) (x : Tree) (T : Ty) : El T :=
  match x with
  | .slot i => ρ i T
  | .atom i => match T with
    | .bool => decide (i = 1)
    | .arr A B => zero (.arr A B)
  | .binder _ b => match T with
    | .arr A B => fun a => interp (A::Γ) (extend ρ A a) b B
    | .bool => false
  | .pair f u => match check Γ u with
    | some A => interp Γ ρ f (.arr A T) (interp Γ ρ u A)
    | none => zero T
  | .select c l r => match (interp Γ ρ c .bool : Bool) with
    | true => interp Γ ρ l T
    | false => interp Γ ρ r T

theorem agreement (h : Typed Γ t A) (ρ : Env) :
    interp Γ ρ (encode t) A = denote Γ ρ t A := by
  induction h generalizing ρ with
  | var => rfl
  | lit => rename_i b; cases b <;> rfl
  | lam _ i => funext x; exact i _
  | app _ x i j => rw [encode,interp,type_iff.mpr x,app_den x]; simp only [i,j]
  | branch _ _ _ i j k => rw [encode,interp,denote,i,j,k]; rfl
end AllYouNeedIsLean.Laws
