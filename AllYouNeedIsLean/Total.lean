import AllYouNeedIsLean.Specification

namespace AllYouNeedIsLean
open STLC Core Codec

inductive Exact : Nat → Term → Term → Prop where
  | refl : Exact 0 t t
  | step : Step t u → Exact n u v → Exact (n+1) t v

theorem exact_exists (s : Steps t v) : ∃ n, Exact n t v := by
  induction s with
  | refl => exact ⟨_, .refl⟩
  | more step _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .step step h⟩

theorem Exact.steps (e : Exact n t v) : Steps t v := by
  induction e with
  | refl => exact .refl
  | step s _ ih => exact .more s ih

theorem cannot_step (h : Value t) (s : Step t u) : False := by
  have := (normal h).symm.trans (step_exec s)
  contradiction

theorem Exact.bound (e : Exact n t v) (hv : Value v) :
    Within m t w ↔ n ≤ m ∧ v = w := by
  induction e generalizing m with
  | refl =>
    constructor
    · intro h
      cases h with
      | stop => exact ⟨Nat.zero_le _, rfl⟩
      | step s => exact (cannot_step hv s).elim
    · rintro ⟨_, rfl⟩; exact .stop hv
  | step s _ ih =>
    constructor
    · intro h
      cases h with
      | stop h => exact (cannot_step h s).elim
      | step r k =>
        cases deterministic s r
        obtain ⟨le, eq⟩ := (ih hv).mp k
        exact ⟨Nat.succ_le_succ le, eq⟩
    · cases m with
      | zero => exact fun h => (Nat.not_lt_zero _ h.1).elim
      | succ m => exact fun h => .step s ((ih hv).mpr ⟨Nat.le_of_succ_le_succ h.1, h.2⟩)

theorem Exact.least (e : Exact n t v) (hv : Value v) : Least t v n :=
  ⟨(e.bound hv).mpr ⟨Nat.le_refl _, rfl⟩, fun _ _ h => ((e.bound hv).mp h).1⟩

theorem least_unique (a : Least t v n) (b : Least t w m) : n = m ∧ v = w := by
  have av := run_sound (within_iff.mp a.1)
  have bw := run_sound (within_iff.mp b.1)
  exact ⟨Nat.le_antisymm (a.2 _ _ b.1) (b.2 _ _ a.1), unique av.1 bw.1 av.2 bw.2⟩

namespace Total

structure Program where
  term : Term
  typed : ∃ A, Typed [] term A

def Reduces (y x : Program) := Step x.term y.term

theorem accessible (p : Program) (hv : Value v) (h : Steps p.term v) :
    Acc Reduces p := by
  generalize e : p.term = t at h
  induction h generalizing p with
  | refl =>
    constructor
    intro y hy
    exact (cannot_step hv (e ▸ (show Step p.term y.term from hy))).elim
  | more s _ ih =>
    constructor
    intro y hy
    have s' : Step _ y.term := e ▸ (show Step p.term y.term from hy)
    exact ih y hv (deterministic s' s)

instance : WellFoundedRelation Program where
  rel := Reduces
  wf := by
    constructor
    intro p
    obtain ⟨_, h⟩ := p.typed
    obtain ⟨_, s, val, _⟩ := terminates h
    exact accessible p val s

def advance (p : Program) (h : step? p.term = some u) : Program :=
  ⟨u, by obtain ⟨A, ht⟩ := p.typed; exact ⟨A, preservation (step_sound h) ht⟩⟩

/-- Count actual CBV transitions. The well-foundedness proof is erased. -/
def cost (p : Program) : Nat :=
  match h : step? p.term with
  | none => 0
  | some _ => cost (advance p h) + 1
termination_by p
decreasing_by exact step_sound h

theorem cost_exact (p : Program) : ∃ v, Exact (cost p) p.term v ∧ Value v := by
  induction p using (inferInstance : WellFoundedRelation Program).wf.induction with
  | h p ih =>
    rw [cost]
    split
    · rename_i e
      obtain ⟨_, h⟩ := p.typed
      rcases progress h with hv | ⟨u, s⟩
      · exact ⟨_, .refl, hv⟩
      · rw [step_exec s] at e; contradiction
    · rename_i u e
      obtain ⟨v, k, val⟩ := ih (advance p e) (step_sound e)
      exact ⟨v, .step (step_sound e) k, val⟩

def inScope (d : Nat) : Term → Bool
  | .var i => decide (i < d)
  | .lit _ => true
  | .lam _ b => inScope (d+1) b
  | .app f x => inScope d f && inScope d x
  | .branch c l r => inScope d c && inScope d l && inScope d r

theorem typed_scope (h : Typed Γ t A) : inScope Γ.length t = true := by
  induction h with
  | var e => obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp e; exact decide_eq_true h
  | _ => simp_all [inScope]

def budget (p : Program) (limit : Option Nat) : Nat :=
  match limit with
  | some n => n
  | none => cost p

def dispatch (limit : Option Nat) (t : Term) : Except String String :=
  if inScope 0 t then
    match h : inferTy [] t with
    | none => .error "ill-typed term"
    | some A => emit t (budget ⟨t, ⟨A, sound h⟩⟩ limit)
  else .error "open term"

def compileWith (limit : Option Nat) (s : String) : Except String String :=
  match readAll term s with
  | .error _ => .error "syntax error"
  | .ok t => dispatch limit t

def compile := compileWith none

theorem dispatch_typed (ht : Typed [] t A) :
    dispatch limit t = emit t (budget ⟨t, ⟨A, ht⟩⟩ limit) := by
  have closed : inScope 0 t = true := typed_scope ht
  unfold dispatch
  simp only [closed, ite_true]
  split
  · rename_i e; rw [complete ht] at e; contradiction
  · rfl

theorem compile_valid (src : Text TermG s t) (ht : Typed [] t A) :
    ∃ n v, Least t v n ∧ compile s = .ok (render t (encode t) v A n) ∧
      Output s (render t (encode t) v A n) t A v n := by
  let p : Program := ⟨t, ⟨A, ht⟩⟩
  obtain ⟨v, k, val⟩ := cost_exact p
  have e : Exact (cost p) t v := k
  have least := e.least val
  refine ⟨cost p, v, least, ?_, src, ht, least, Surface.file_form _ _ _ _ _,
    ⟨ht, roundtrip t, certify rfl (run_both least.1), ?_⟩,
    fun b => steps_iff (t := t) (u := .lit b), fun _ h => reflect h rfl⟩
  · unfold compile compileWith
    rw [terms.read.mpr src]
    exact (dispatch_typed ht).trans (emit_ok ht least.1)
  · rw [run_both least.1]; simp

theorem on_success (h : compileWith limit s = .ok out) :
    ∃ t A, Text TermG s t ∧ ∃ ht : Typed [] t A,
      emit t (budget ⟨t, ⟨A, ht⟩⟩ limit) = .ok out := by
  unfold compileWith at h
  split at h
  · contradiction
  rename_i t e
  unfold dispatch at h
  split at h
  · split at h
    · contradiction
    · rename_i A ht
      exact ⟨t, A, terms.read.mp e, sound ht, h⟩
  contradiction

theorem total_iff : (∃ o, compile s = .ok o) ↔ Valid s := by
  constructor
  · rintro ⟨o, e⟩
    obtain ⟨t, A, src, ht, _⟩ := on_success e
    exact ⟨t, A, src, ht⟩
  · rintro ⟨t, A, src, ht⟩
    obtain ⟨_, _, _, ok, _⟩ := compile_valid src ht
    exact ⟨_, ok⟩

theorem failure_iff : (∃ err, compile s = .error err) ↔ ¬Valid s := by
  rw [← total_iff]
  cases compile s <;> simp

theorem compile_correct (h : compile s = .ok o) : ∃ t A v n, Output s o t A v n ∧
    o = render t (encode t) v A n := by
  obtain ⟨t, A, src, ht⟩ := total_iff.mp ⟨o, h⟩
  obtain ⟨n, v, _, ok, cert⟩ := compile_valid src ht
  rw [h] at ok
  rw [Except.ok.inj ok]
  exact ⟨_, _, _, _, cert, rfl⟩

theorem monotone (a : Within n t v) (le : n ≤ m) : Within m t v := by
  have r := run_sound (within_iff.mp a)
  obtain ⟨k, e⟩ := exact_exists r.1
  exact (e.bound r.2).mpr ⟨Nat.le_trans ((e.bound r.2).mp a).1 le, rfl⟩

theorem more_fuel (e : translate "lean" s n = .ok o) (le : n ≤ m) :
    ∃ t A v, Text TermG s t ∧ Typed [] t A ∧ o = render t (encode t) v A n ∧
      translate "lean" s m = .ok (render t (encode t) v A m) := by
  obtain ⟨t, A, v, src, ht, h, rfl⟩ := translate_iff.mp e
  exact ⟨t, A, v, src, ht, rfl, translate_iff.mpr ⟨_, _, _, src, ht, monotone h le, rfl⟩⟩

theorem limited_agrees (p : Output s o t A v n) (le : n ≤ m) :
    compileWith (some m) s = .ok (render t (encode t) v A m) ∧
    translate "lean" s m = .ok (render t (encode t) v A m) := by
  have k := monotone p.cost.1 le
  refine ⟨?_, translate_iff.mpr ⟨_, _, _, p.source, p.typed, k, rfl⟩⟩
  unfold compileWith
  rw [terms.read.mpr p.source]
  exact (dispatch_typed p.typed).trans (emit_ok p.typed k)

theorem no_disagreement (t : Term) (n : Nat) :
    emit t n ≠ .error "translation disagreement" := by
  cases h : inferTy [] t with
  | none => simp [emit, h]; intro e; have h := Except.error.inj e; contradiction
  | some A =>
    cases r : runSource n t with
    | none => simp [emit, h, r]; intro e; have h := Except.error.inj e; contradiction
    | some v => rw [emit_ok (sound h) (within_iff.mpr r)]; intro e; contradiction

inductive Failure : Option Nat → String → String → Prop where
  | parse : (¬∃ t, Text TermG s t) → Failure k s "syntax error"
  | free : Text TermG s t → inScope 0 t = false → Failure k s "open term"
  | type : Text TermG s t → inScope 0 t = true → (¬∃ A, Typed [] t A) →
      Failure k s "ill-typed term"
  | fuel : Text TermG s t → Typed [] t A → (¬∃ v, Within n t v) →
      Failure (some n) s "evaluation budget exhausted"

theorem error_iff : compileWith k s = .error msg ↔ Failure k s msg := by
  constructor
  · intro h
    unfold compileWith at h
    split at h
    · rename_i e
      cases h
      exact .parse (terms.reject.mp ⟨_, e⟩)
    rename_i t ht
    have src := terms.read.mp ht
    unfold dispatch at h
    split at h
    · rename_i scope
      split at h
      · rename_i bad
        cases h
        apply Failure.type src scope
        rintro ⟨_, typ⟩
        rw [complete typ] at bad; contradiction
      · rename_i A ha
        have typed := sound ha
        cases k with
        | none =>
          obtain ⟨v, path, val⟩ := cost_exact ⟨t, ⟨_, typed⟩⟩
          have ok := emit_ok typed (path.least val).1
          change emit t (cost ⟨t, ⟨A, typed⟩⟩) = _ at h
          rw [ok] at h; contradiction
        | some n =>
          change emit t n = _ at h
          cases r : runSource n t with
          | some v => rw [emit_ok typed (within_iff.mpr r)] at h; contradiction
          | none =>
            simp [emit, ha, r] at h
            cases h
            apply Failure.fuel src typed
            rintro ⟨_, hv⟩
            rw [within_iff.mp hv] at r; contradiction
    · rename_i e; cases h; exact .free src (Bool.eq_false_iff.mpr e)
  · intro h
    cases h with
    | parse bad =>
      obtain ⟨_, e⟩ := terms.reject.mpr bad
      unfold compileWith; rw [e]
    | free src e => simp [compileWith, terms.read.mpr src, dispatch, e]
    | @type s t _ src e bad =>
      have hn : inferTy [] t = none := by
        cases h : inferTy [] t with
        | none => rfl
        | some A => exact (bad ⟨_, sound h⟩).elim
      simp [compileWith, terms.read.mpr src, dispatch, e]
      split
      · rfl
      · rename_i h; rw [hn] at h; contradiction
    | @fuel s t A n src ht bad =>
      have hn : runSource n t = none := by
        cases h : runSource n t with
        | none => rfl
        | some v => exact (bad ⟨_, within_iff.mpr h⟩).elim
      simp only [compileWith, terms.read.mpr src, dispatch_typed ht, budget]
      simp [emit, complete ht, hn]; rfl

end Total
end AllYouNeedIsLean
