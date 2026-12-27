import Grammar.Base

namespace Grammar

structure DeterministicAutomaton (α Q : Type) where
  init : Q
  isAcc : Q → Bool
  δ : Q → α → Q

inductive Trace {α Q : Type} (da : DeterministicAutomaton α Q) : Bool → Q → List α → Type where
  | stop (q : Q) : Trace da (da.isAcc q) q []
  | step (q : Q) (c : α) {b : Bool} {w : List α}
    (rest : Trace da b (da.δ q c) w) :
    Trace da b q (c :: w)

def runTrace {α Q : Type}
    (da : DeterministicAutomaton α Q)
    (q : Q)
    (w : List α) :
    Σ b : Bool, Trace da b q w :=
    match w with
    | [] => ⟨da.isAcc q, Trace.stop q⟩
    | c :: cs =>
      let ⟨b, t⟩ := runTrace da (da.δ q c) cs
      ⟨b, Trace.step q c t⟩

theorem traceResultUnique
    {α Q : Type}
    {da : DeterministicAutomaton α Q}
    {q : Q}
    {w : List α}
    {b₁ b₂ : Bool}
    (t₁ : Trace da b₁ q w)
    (t₂ : Trace da b₂ q w) :
    b₁ = b₂ := by
  induction t₁ generalizing b₂ with
  | stop q =>
    cases t₂
    rfl

  | step q c rest₁ ih =>
    cases t₂ with
    | step _ _ rest₂ =>
      exact ih rest₂

theorem traceDisjoint
    {α Q : Type}
    {da : DeterministicAutomaton α Q}
    {q : Q}
    (w : List α)
    (t₁ : Trace da true q w)
    (t₂ : Trace da false q w) :
    False := by
  have h : true = false := traceResultUnique t₁ t₂
  cases h

end Grammar
