import AllYouNeedIsLean.Composition
import AllYouNeedIsLean.Certificate

namespace AllYouNeedIsLean.Laws
open STLC Core Codec Total Reader

theorem scope (t : Term) (d : Nat) : inScope d t = true ↔ ∀ i, Free t i → i < d := by
  induction t generalizing d with
  | lam A t ih =>
    rw [inScope,ih]
    constructor
    · intro h i e; exact Nat.lt_of_succ_lt_succ (h (i+1) e)
    · intro h i e
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (h i e)
  | _ => simp [inScope,Free, *,or_imp,forall_and,and_assoc]

theorem output_read (src : Text TermG s t) (ok : compile s = .ok o) :
    recover o = some t ∧ recover (o ++ "\n") = some t ∧
    compile (showTerm t) = .ok o ∧ normalize term showTerm s = .ok (showTerm t) := by
  obtain ⟨u,A,v,n,p,rfl⟩ := compile_correct ok
  cases terms.unambiguous src p.source
  have r := read_render p.typed p.cost.1 (.inl rfl)
  exact ⟨r,read_render p.typed p.cost.1 (.inr rfl),inverse ok r,
    (normalize_text terms _ printed_term src).1⟩

theorem output_injective (a : Text TermG s t) (b : Text TermG z u)
    (p : compile s = .ok o) (q : compile z = .ok o) : t = u :=
  Option.some.inj ((output_read a p).1.symm.trans (output_read b q).1)

theorem bounded_reverse (h : translate "lean" s n = .ok o) :
    ∃ t, Text TermG s t ∧ recover o = some t ∧ translate "lean" (showTerm t) n = .ok o := by
  obtain ⟨t,A,v,src,ht,r,rfl⟩ := translate_iff.mp h
  exact ⟨_,src,read_render ht r (.inl rfl),translate_iff.mpr ⟨_,_,_,printed_term t,ht,r,rfl⟩⟩

theorem reader_sound (h : recover s = some t) : ∃ A v n, Typed [] t A ∧ Within n t v ∧
    (s = render t (encode t) v A n ∨ s = render t (encode t) v A n ++ "\n") := by
  unfold recover at h
  cases e : extract s with
  | error => rw [e] at h; contradiction
  | ok f =>
    rw [e] at h
    change (emit f.original f.fuel).toOption.bind _ = _ at h
    cases g : emit f.original f.fuel with
    | error => rw [g] at h; change none = some t at h; cases h
    | ok o =>
      rw [g] at h
      change (if s = o ∨ s = o ++ "\n" then some f.original else none) = some t at h
      split at h
      · cases h
        obtain ⟨A,v,ht,r,rfl⟩ := emit_iff.mp g
        exact ⟨_,_,_,ht,r,by assumption⟩
      · cases h

theorem minimal (ht : Typed [] t A) : ∃ v n, Least t v n ∧
    ∀ w m, Least t w m → n = m ∧ v = w := by
  obtain ⟨v,e,hv⟩ := cost_exact ⟨t,⟨_,ht⟩⟩
  exact ⟨_,_,e.least hv,fun _ _ => least_unique (e.least hv)⟩

theorem bounded_success (h : compileWith (some n) s = .ok o) (le : n ≤ m) :
    ∃ t A v, Text TermG s t ∧ Typed [] t A ∧ o = render t (encode t) v A n ∧
      compileWith (some m) s = .ok (render t (encode t) v A m) := by
  obtain ⟨t,A,src,ht,ok⟩ := on_success h
  obtain ⟨B,v,hb,r,rfl⟩ := emit_iff.mp ok
  refine ⟨_,_,_,src,hb,rfl,?_⟩
  unfold compileWith
  rw [terms.read.mpr src]
  exact (dispatch_typed hb).trans (emit_ok hb (monotone r le))

theorem core_finite (h : check [] x = some A) (p : Nat → Tree) (start : p 0 = x)
    (steps : ∀ n, Edge (p n) (p (n+1))) : False := by
  obtain ⟨t,rfl,ht,_⟩ := image h
  have range (n : Nat) : encode (back (p n)) = p n := by
    induction n with
    | zero => simp [start,back]
    | succ n i =>
      have s := steps n
      rw [← i] at s
      obtain ⟨u,_,e⟩ := (step_iff _ _).mp s
      rw [← e]; simp [back]
  apply no_infinite ht (fun n => back (p n)) (by simp [back,start])
  intro n
  apply bisim.mp
  rw [range,range]
  exact steps n
end AllYouNeedIsLean.Laws
