import AllYouNeedIsLean.Total

namespace AllYouNeedIsLean.Laws
open STLC Core Term
variable {Γ Δ Θ : Ctx} {A : Ty} {t u : Term}

theorem image (h : check Γ x = some A) :
    ∃ t, encode t = x ∧ Typed Γ t A ∧ ∀ u, encode u = x → u = t := by
  suffices ∃ t, encode t = x by
    obtain ⟨t,rfl⟩ := this
    exact ⟨_,rfl,type_iff.mp h,fun _ e => inj e⟩
  induction x generalizing Γ A with
  | slot i => exact ⟨var i,rfl⟩
  | atom n =>
    match n with
    | 0 => exact ⟨lit false,rfl⟩
    | 1 => exact ⟨lit true,rfl⟩
    | n+2 => simp [check] at h; exact False.elim (by omega)
  | binder a x _ ih =>
    simp [check, Option.bind_eq_some_iff] at h
    obtain ⟨B,b,C,c,_⟩ := h
    obtain ⟨t,rfl⟩ := ih c
    exact ⟨lam B t,by rw [encode,pack_unpack b]⟩
  | pair f x i j =>
    simp only [check] at h
    split at h <;> try contradiction
    obtain ⟨t,rfl⟩ := i (by assumption)
    obtain ⟨u,rfl⟩ := j (by assumption)
    exact ⟨app t u,rfl⟩
  | select c l r i j k =>
    simp only [check] at h
    split at h <;> try contradiction
    obtain ⟨t,rfl⟩ := i (by assumption)
    obtain ⟨u,rfl⟩ := j (by assumption)
    obtain ⟨v,rfl⟩ := k (by assumption)
    exact ⟨branch t u v,rfl⟩

def Free : Term → Nat → Prop
  | var i,j => i = j
  | lit _,_ => False
  | lam _ b,i => Free b (i+1)
  | app f x,i => Free f i ∨ Free x i
  | branch c l r,i => Free c i ∨ Free l i ∨ Free r i

def Slot : Tree → Nat → Prop
  | .slot i,j => i = j
  | .atom _,_ => False
  | .binder _ b,i => Slot b (i+1)
  | .pair f x,i => Slot f i ∨ Slot x i
  | .select c l r,i => Slot c i ∨ Slot l i ∨ Slot r i

theorem slots (t : Term) (i : Nat) : Slot (encode t) i ↔ Free t i := by
  induction t generalizing i <;> simp [Slot,encode,Free, *]

theorem closed_iff : (∀ i, ¬Slot (encode t) i) ↔ ∀ i, ¬Free t i := by simp [slots]

theorem shift (t : Term) (ρ : Ren) (i : Nat) :
    Free (ren ρ t) i ↔ ∃ j, Free t j ∧ ρ j = i := by
  induction t generalizing ρ i with
  | lam A t ih =>
    rw [ren,Free,ih]
    constructor
    · rintro ⟨_|j,h,e⟩
      · contradiction
      · exact ⟨j,h,Nat.succ.inj e⟩
    · rintro ⟨j,h,e⟩; exact ⟨j+1,h,congrArg Nat.succ e⟩
  | _ => simp [Free,ren, *,or_and_right,exists_or]

theorem capture (t : Term) (σ : Sub) (i : Nat) :
    Free (sub σ t) i ↔ ∃ j, Free t j ∧ Free (σ j) i := by
  induction t generalizing σ i with
  | lam A t ih =>
    rw [sub,Free,ih]
    constructor
    · rintro ⟨_|j,h,e⟩
      · contradiction
      · exact ⟨j,h,by simpa [liftS,cons,shift] using e⟩
    · rintro ⟨j,h,e⟩; exact ⟨j+1,h,by simpa [liftS,cons,shift] using e⟩
  | _ => simp [Free,sub, *,or_and_right,exists_or]

theorem support (t : Term) (σ τ : Sub) (h : ∀ i, Free t i → σ i = τ i) :
    sub σ t = sub τ t := by
  induction t generalizing σ τ with
  | var i => exact h i rfl
  | lit => rfl
  | lam A t ih =>
    apply congrArg (lam A)
    apply ih
    intro i e
    cases i with
    | zero => rfl
    | succ i => exact congrArg (ren Nat.succ) (h i e)
  | app _ _ i j => rw [sub,sub,i σ τ (fun k e => h k (.inl e)),j σ τ (fun k e => h k (.inr e))]
  | branch _ _ _ i j k =>
    rw [sub,sub,i σ τ (fun a e => h a (.inl e)),j σ τ (fun a e => h a (.inr (.inl e))),
      k σ τ (fun a e => h a (.inr (.inr e)))]

theorem reindex (h : Typed Γ t A) (ρ : Ren)
    (ok : ∀ i T, Free t i → Γ[i]? = some T → Δ[ρ i]? = some T) :
    check Δ (rename ρ (encode t)) = some A := by
  rw [rename_encode,type_iff]
  induction h generalizing Δ ρ with
  | lit => exact .lit
  | var h => exact .var (ok _ _ rfl h)
  | app _ _ i j => exact .app (i _ fun k B e => ok k B (.inl e)) (j _ fun k B e => ok k B (.inr e))
  | branch _ _ _ i j k =>
    exact .branch (i _ fun a B e => ok a B (.inl e)) (j _ fun a B e => ok a B (.inr (.inl e)))
      (k _ fun a B e => ok a B (.inr (.inr e)))
  | lam _ ih =>
    apply Typed.lam
    apply ih
    intro i B e g
    cases i with
    | zero => exact g
    | succ i => simpa [liftR] using ok i B e (by simpa using g)

def Fits (Γ Δ : Ctx) (σ : Sub) := ∀ i T, Γ[i]? = some T → Typed Δ (σ i) T

theorem sub_identity (Γ : Ctx) : Fits Γ Γ var ∧ ∀ t, replace (encode ∘ var) (encode t) = encode t :=
  ⟨fun _ _ h => .var h,fun t => by rw [replace_encode,sub_id]⟩

theorem compose (a : Fits Γ Δ σ) (b : Fits Δ Θ τ) :
    Fits Γ Θ (sub τ ∘ σ) ∧ ∀ t, replace (encode ∘ τ) (replace (encode ∘ σ) (encode t)) =
      replace (encode ∘ (sub τ ∘ σ)) (encode t) :=
  ⟨fun i T h => sub_typed (a i T h) τ b, fun t => by simp only [replace_encode,sub_sub]⟩

theorem natural (h : decode x = some t) (ρ : Ren) :
    rename ρ x = encode u ↔ ren ρ t = u := by
  rw [← Core.reverse h,rename_encode]
  exact ⟨inj,congrArg encode⟩
end AllYouNeedIsLean.Laws

namespace AllYouNeedIsLean.Laws
open STLC Term Core

def chain (σ τ : Sub) : Sub := sub τ ∘ σ
theorem context_laws (σ τ υ : Sub) :
    chain var σ = σ ∧ chain σ var = σ ∧ chain (chain σ τ) υ = chain σ (chain τ υ) := by
  refine ⟨rfl, funext (fun i => sub_id (σ i)), funext (fun i => sub_sub (σ i) τ υ)⟩

theorem index_comp (ρ τ : Ren) (t : Term) :
    rename τ (rename ρ (encode t)) = rename (τ ∘ ρ) (encode t) := by
  rw [rename_encode,rename_encode,rename_encode,ren_ren]

theorem unused (t : Term) (i : Nat) (v : Term) (h : ¬Free t i) :
    sub (fun j => if j = i then v else var j) t = t := by
  refine Eq.trans (support t _ var ?_) (sub_id t)
  intro j hj
  simp only [ite_eq_right (show j ≠ i from fun e => h (e ▸ hj))]

theorem rename_back (h : decode x = some t) (ρ : Ren) :
    decode (rename ρ x) = some (ren ρ t) := by
  rw [← Core.reverse h,rename_encode,roundtrip]
end AllYouNeedIsLean.Laws
