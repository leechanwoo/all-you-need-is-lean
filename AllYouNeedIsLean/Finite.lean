import AllYouNeedIsLean.Meaning
namespace AllYouNeedIsLean.Laws
open STLC Term
variable {A B : Ty}

def tables {X Y : Type} [DecidableEq X] (d : Y) (ys : List Y) : List X → List (X → Y)
  | [] => [fun _ => d]
  | x::xs => ys.flatMap fun y => (tables d ys xs).map fun g a => if a = x then y else g a

theorem cover {X Y : Type} [DecidableEq X] (d : Y) (ys : List Y) (all : ∀ y, y ∈ ys)
    (f : X → Y) (xs : List X) : ∃ g ∈ tables d ys xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_,.head _,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨f x,all _,List.mem_map.mpr ⟨g,hg,rfl⟩⟩,?_⟩
    intro a h
    split
    · subst a; rfl
    · exact e a ((List.mem_cons.mp h).resolve_left (by assumption))

structure FiniteModel (A : Ty) where
  elems : List (El A)
  all : ∀ x, x ∈ elems
  eq : DecidableEq (El A)

def model : (A : Ty) → FiniteModel A
  | .bool => ⟨[false,true],by change ∀ x : Bool, x ∈ [false,true]; decide,inferInstanceAs (DecidableEq Bool)⟩
  | .arr A B =>
    let a := model A
    let b := model B
    letI := a.eq
    letI := b.eq
    ⟨tables (zero B) b.elems a.elems,by
      intro f
      obtain ⟨g,h,e⟩ := cover (zero B) _ b.all f a.elems
      have p : g = f := funext fun x => e x (a.all _)
      exact p ▸ h,
      fun f g => decidable_of_iff (a.elems.all (fun x => @decide (f x = g x) (b.eq _ _)) = true) (by
        rw [List.all_eq_true]; simp only [decide_eq_true_eq]; exact
        ⟨fun e => funext fun x => e x (a.all _),fun e x _ => congrFun e x⟩)⟩

def Quote (A : Ty) := ∀ (Γ : Ctx) (d : El A),
  ∃ t, Typed Γ t A ∧ ∀ ρ, denote Γ ρ t A = d

def Test (A : Ty) := ∀ (Γ : Ctx) (t : Term), Typed Γ t A → ∀ d : El A,
  ∃ p, Typed Γ p .bool ∧ ∀ ρ, denote Γ ρ p .bool = true ↔ denote Γ ρ t A = d

theorem quote_arrow (ta : Test A) (qb : Quote B) : Quote (.arr A B) := by
  intro Γ f
  suffices ∀ xs : List (El A), ∃ t, Typed (A::Γ) t B ∧
      ∀ ρ, ρ 0 A ∈ xs → denote (A::Γ) ρ t B = f (ρ 0 A) by
    obtain ⟨t,h,e⟩ := this (model A).elems
    refine ⟨lam A t,.lam h,fun ρ => ?_⟩
    funext x
    change denote (A::Γ) (extend ρ A x) t B = f x
    simpa [extend] using e (extend ρ A x) ((model A).all _)
  intro xs
  induction xs with
  | nil =>
    obtain ⟨t,h,_⟩ := qb (A::Γ) (zero B)
    exact ⟨t,h,by simp⟩
  | cons a xs ih =>
    obtain ⟨l,hl,el⟩ := qb (A::Γ) (f a)
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨p,hp,ep⟩ := ta (A::Γ) (var 0) (.var rfl) a
    refine ⟨_,.branch hp hl hr,?_⟩
    intro ρ h
    rw [denote]
    cases e : (denote (A::Γ) ρ p .bool : Bool) with
    | true =>
      have g : ρ 0 A = a := (ep ρ).mp e
      rw [g]; exact el _
    | false =>
      apply er
      exact (List.mem_cons.mp h).resolve_left fun g => Bool.false_ne_true (e.symm.trans ((ep ρ).mpr g))

theorem test_arrow (qa : Quote A) (tb : Test B) : Test (.arr A B) := by
  intro Γ f hf g
  suffices ∀ xs : List (El A), ∃ p, Typed Γ p .bool ∧ ∀ ρ,
      denote Γ ρ p .bool = true ↔ ∀ a ∈ xs, denote Γ ρ f (.arr A B) a = g a by
    obtain ⟨p,h,e⟩ := this (model A).elems
    exact ⟨p,h,fun ρ => (e ρ).trans ⟨fun k => funext fun a => k a ((model A).all _),
      fun k a _ => congrFun k a⟩⟩
  intro xs
  induction xs with
  | nil => exact ⟨lit true,.lit,by simp [denote]; exact fun _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨x,hx,ex⟩ := qa Γ a
    obtain ⟨p,hp,ep⟩ := tb Γ _ (.app hf hx) (g a)
    obtain ⟨q,hq,eq⟩ := ih
    refine ⟨branch p q (lit false),.branch hp hq .lit,fun ρ => ?_⟩
    have e := ep ρ
    rw [app_den hx,ex] at e
    rw [denote,List.forall_mem_cons,← e,← eq]
    cases (denote Γ ρ p .bool : Bool) <;> simp [denote]; exact fun _ => rfl

theorem definable (A : Ty) : Quote A ∧ Test A := by
  induction A with
  | bool =>
    constructor
    · exact fun _ d => ⟨lit d,.lit,fun _ => rfl⟩
    · intro Γ t h d
      cases d with
      | true => exact ⟨t,h,fun _ => Iff.rfl⟩
      | false =>
        refine ⟨branch t (lit false) (lit true),.branch h .lit .lit,fun ρ => ?_⟩
        rw [denote]
        cases (denote Γ ρ t .bool : Bool)
        · exact ⟨fun _ => rfl,fun _ => rfl⟩
        · exact ⟨fun e => (Bool.false_ne_true e).elim,fun e => (Bool.false_ne_true e.symm).elim⟩
  | arr _ _ a b => exact ⟨quote_arrow a.2 b.1,test_arrow a.1 b.2⟩
end AllYouNeedIsLean.Laws
