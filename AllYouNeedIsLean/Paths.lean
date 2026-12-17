import AllYouNeedIsLean.Binding
namespace AllYouNeedIsLean.Laws
open STLC Core

abbrev Edge (x y : Tree) := next? x = some y

theorem bisim : Edge (encode t) (encode u) ↔ Step t u := by
  rw [Edge,step_iff]
  constructor
  · rintro ⟨v,h,e⟩; cases inj e; exact h
  · exact fun h => ⟨_,h,rfl⟩

inductive Path (R : α → α → Prop) : α → List α → Prop where
  | nil : Path R t []
  | cons : R t u → Path R u xs → Path R t (u::xs)

theorem paths : Path Edge (encode t) ys ↔ ∃ xs, Path Step t xs ∧ xs.map encode = ys := by
  constructor
  · induction ys generalizing t with
    | nil => exact fun _ => ⟨[],.nil,rfl⟩
    | cons y ys ih =>
      intro h; cases h; rename_i s p
      obtain ⟨u,h,rfl⟩ := (step_iff _ _).mp s
      obtain ⟨xs,hx,rfl⟩ := ih p
      exact ⟨_,.cons h hx,rfl⟩
  · rintro ⟨xs,h,rfl⟩
    induction h with
    | nil => exact .nil
    | cons h _ i => exact .cons (bisim.mpr h) i

theorem path_inj {xs ys : List Term} (e : xs.map encode = ys.map encode) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using e.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj e
      rw [inj a,ih b]

inductive Count : Nat → Tree → Tree → Prop where
  | refl : Count 0 x x
  | step : Edge x y → Count n y z → Count (n+1) x z

theorem count_iff : Count n (encode t) y ↔ ∃ u, Exact n t u ∧ encode u = y := by
  constructor
  · induction n generalizing t with
    | zero => intro h; cases h; exact ⟨_,.refl,rfl⟩
    | succ n ih =>
      intro h
      cases h with
      | step s k =>
        obtain ⟨u,h,rfl⟩ := (step_iff _ _).mp s
        obtain ⟨v,e,rfl⟩ := ih k
        exact ⟨_,.step h e,rfl⟩
  · rintro ⟨u,e,rfl⟩
    induction e with
    | refl => exact .refl
    | step s _ i => exact .step (bisim.mpr s) i

theorem terminal (t : Term) : (value (encode t) = true ↔ Value t) ∧
    (next? (encode t) = none ↔ step? t = none) := by
  rw [value_encode,next_encode]
  exact ⟨⟨of_isVal,value_test⟩,by cases step? t <;> simp⟩

theorem safe (h : check [] x = some A) (r : Reach x y) :
    check [] y = some A ∧ (value y = true ∨ ∃ z, Edge y z) := by
  induction r with
  | more s _ ih =>
    obtain ⟨t,rfl,ht,_⟩ := image h
    obtain ⟨u,e,rfl⟩ := (step_iff _ _).mp s
    exact ih (type_iff.mpr (preservation e ht))
  | refl =>
    refine ⟨h,?_⟩
    obtain ⟨t,rfl,ht,_⟩ := image h
    rcases progress ht with v | ⟨u,s⟩
    · exact .inl ((terminal _).1.mpr v)
    · exact .inr ⟨_,bisim.mpr s⟩

theorem finite_path (r : Steps t v) (hv : Value v) (p : Nat → Term)
    (start : p 0 = t) (step : ∀ n, Step (p n) (p (n+1))) : False := by
  induction r generalizing p with
  | refl => exact cannot_step hv (start ▸ step 0)
  | more s _ ih =>
    exact ih hv (fun n => p (n+1)) (deterministic (start ▸ step 0) s) (fun n => step (n+1))

theorem no_infinite (h : Typed [] t A) (p : Nat → Term) (start : p 0 = t) :
    ¬∀ n, Step (p n) (p (n+1)) := by
  obtain ⟨_,r,v,_⟩ := terminates h
  exact finite_path r v p start
end AllYouNeedIsLean.Laws
