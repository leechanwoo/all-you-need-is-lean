import AllYouNeedIsLean.STLC

namespace AllYouNeedIsLean.STLC
open Term

theorem ren_ren (t : Term) (ρ τ : Ren) :
    ren τ (ren ρ t) = ren (τ ∘ ρ) t := by
  induction t generalizing ρ τ <;> simp [ren, *]
  congr 2
  funext i
  cases i <;> rfl

theorem sub_ren (t : Term) (ρ : Ren) (σ : Sub) :
    sub σ (ren ρ t) = sub (σ ∘ ρ) t := by
  induction t generalizing ρ σ <;> simp [sub, ren, *]
  congr 1
  funext i
  cases i <;> rfl

theorem ren_sub (t : Term) (σ : Sub) (ρ : Ren) :
    ren ρ (sub σ t) = sub (ren ρ ∘ σ) t := by
  induction t generalizing σ ρ <;> simp [sub, ren, *]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [liftS, cons, ren_ren]; rfl

theorem sub_sub (t : Term) (σ τ : Sub) :
    sub τ (sub σ t) = sub (sub τ ∘ σ) t := by
  induction t generalizing σ τ <;> simp [sub, *]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [liftS, cons, sub_ren, ren_sub]; rfl

theorem sub_id (t : Term) : sub var t = t := by
  have e : liftS var = var := by funext i; cases i <;> rfl
  induction t <;> simp [sub, *]

theorem fusion (t v : Term) (σ : Sub) :
    beta (sub (liftS σ) t) v = sub (cons v σ) t := by
  unfold beta
  rw [sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change sub (cons v var) (ren Nat.succ (σ i)) = σ i
    rw [sub_ren]
    exact sub_id _

inductive Steps : Term → Term → Prop where
  | refl : Steps t t
  | more : Step t u → Steps u v → Steps t v

theorem Steps.trans (h : Steps t u) (k : Steps u v) : Steps t v := by
  induction h with
  | refl => exact k
  | more s _ ih => exact .more s (ih k)

theorem Steps.map (h : Steps t u) (F : Term → Term)
    (lift : ∀ {a b}, Step a b → Step (F a) (F b)) : Steps (F t) (F u) := by
  induction h with
  | refl => exact .refl
  | more s _ ih => exact .more (lift s) ih

theorem unique (h : Steps t u) (k : Steps t v) (hu : Value u) (hv : Value v) : u = v := by
  induction h with
  | refl =>
    cases k with
    | refl => rfl
    | more s _ => cases ((normal hu).symm.trans (step_exec s))
  | more s _ ih =>
    cases k with
    | refl => cases ((normal hv).symm.trans (step_exec s))
    | more r rs => cases deterministic s r; exact ih rs hu

/-- Set-theoretic interpretation. Only the component at the inferred type matters. -/
def El : Ty → Type
  | .bool => Bool
  | .arr A B => El A → El B

def zero : (A : Ty) → El A
  | .bool => false
  | .arr _ B => fun _ => zero B

abbrev Env := Nat → (A : Ty) → El A

def extend (ρ : Env) (A : Ty) (d : El A) : Env
  | 0, B => if h : A = B then h ▸ d else zero B
  | i+1, B => ρ i B

def denote (Γ : Ctx) (ρ : Env) (t : Term) (T : Ty) : El T :=
  match t with
  | var i => ρ i T
  | lit b => match T with
    | .bool => b
    | .arr A B => zero (.arr A B)
  | lam A body => match T with
    | .arr X B => fun x => denote (A :: Γ) (extend ρ X x) body B
    | .bool => false
  | app f x => match inferTy Γ x with
    | some A => (denote Γ ρ f (.arr A T)) (denote Γ ρ x A)
    | none => zero T
  | branch c l r => match (denote Γ ρ c .bool : Bool) with
    | true => denote Γ ρ l T
    | false => denote Γ ρ r T

/-- A function value takes related inputs to terminating computations of related results. -/
def Rel : (A : Ty) → Term → El A → Prop
  | .bool, v, b => v = lit b
  | .arr A B, f, d => Value f ∧ ∀ x a, Value x → Rel A x a →
      ∃ v, Steps (app f x) v ∧ Value v ∧ Rel B v (d a)

def Matches (Γ : Ctx) (σ : Sub) (ρ : Env) :=
  ∀ i A, Γ[i]? = some A → Value (σ i) ∧ Rel A (σ i) (ρ i A)

theorem fundamental (h : Typed Γ t A) (σ : Sub) (ρ : Env) (ok : Matches Γ σ ρ) :
    ∃ v, Steps (sub σ t) v ∧ Value v ∧ Rel A v (denote Γ ρ t A) := by
  induction h generalizing σ ρ with
  | var e => exact ⟨_, .refl, ok _ _ e⟩
  | lit => exact ⟨_, .refl, .lit, rfl⟩
  | @lam A Γ t B _ ih =>
    refine ⟨_, .refl, .lam, Value.lam, ?_⟩
    intro x d vx rx
    have ext : Matches (A :: Γ) (cons x σ) (extend ρ A d) := by
      intro i T e
      cases i with
      | zero =>
        simp at e
        subst T
        simpa [cons, extend] using And.intro vx rx
      | succ i => exact ok i T (by simpa using e)
    obtain ⟨v, steps, hv, rel⟩ := ih _ _ ext
    rw [← fusion] at steps
    exact ⟨v, .more (.apply vx) steps, hv, rel⟩
  | @app Γ f A B x _ hx ihf ihx =>
    obtain ⟨vf, sf, fv, rf⟩ := ihf σ ρ ok
    obtain ⟨vx, sx, xv, rx⟩ := ihx σ ρ ok
    obtain ⟨v, sv, hv, rel⟩ := rf.2 vx _ xv rx
    refine ⟨v, (sf.map (fun y => app y (sub σ x)) Step.fn).trans
      ((sx.map (app vf) (Step.arg fv)).trans sv), hv, ?_⟩
    simpa only [denote, complete hx] using rel
  | @branch Γ c l A r _ _ _ ihc ihl ihr =>
    obtain ⟨vc, sc, _, rc⟩ := ihc σ ρ ok
    change vc = lit (denote Γ ρ c .bool) at rc
    subst vc
    have steps := sc.map (fun y => branch y (sub σ l) (sub σ r)) Step.cond
    cases e : (denote Γ ρ c .bool : Bool) <;> rw [e] at steps
    · obtain ⟨v, s, hv, rel⟩ := ihr σ ρ ok
      exact ⟨v, steps.trans (.more .no s), hv, by simpa [denote, e] using rel⟩
    · obtain ⟨v, s, hv, rel⟩ := ihl σ ρ ok
      exact ⟨v, steps.trans (.more .yes s), hv, by simpa [denote, e] using rel⟩

def closed (t : Term) (A : Ty) := denote [] (fun _ => zero) t A

theorem terminates (h : Typed [] t A) :
    ∃ v, Steps t v ∧ Value v ∧ Rel A v (closed t A) := by
  have e := fundamental h var (fun _ => zero) (by intro i T he; simp at he)
  rw [sub_id] at e
  exact e

theorem progress (h : Typed [] t A) : Value t ∨ ∃ u, Step t u := by
  obtain ⟨v, s, hv, _⟩ := terminates h
  cases s with
  | refl => exact .inl hv
  | more step _ => exact .inr ⟨_, step⟩

theorem bool_agreement (h : Typed [] t .bool) (b : Bool) :
    Steps t (lit b) ↔ closed t .bool = b := by
  obtain ⟨v, s, _, rel⟩ := terminates h
  change v = lit (closed t .bool) at rel
  subst v
  constructor
  · exact fun k => Term.lit.inj (unique s k .lit .lit)
  · intro e; rw [← e]; exact s

end AllYouNeedIsLean.STLC
