import Grammar

open Grammar

namespace SimpleDFA

inductive Alphabet : Type where
  | a
  | b
  | c

inductive State : Type where
  | q0
  | q1
  | q2
  | qFail

open Alphabet
open State

def G : Grammar Alphabet := ＂ a ＂ ⊗ ＂ b ＂ ⊕ ＂ c ＂

def M : DeterministicAutomaton Alphabet State where
  init := q0
  isAcc
    | q2 => true
    | _ => false
  δ
    | q0, a => q1
    | q0, c => q2
    | q1, b => q2
    | _, _ => qFail

example : Trace M false q0 [ ] := Trace.stop q0
example : Trace M true q0 [c] := Trace.step q0 c (Trace.stop q2)
example : Trace M true q0 [a, b] := Trace.step q0 a (Trace.step q1 b (Trace.stop q2))
example : Trace M false q0 [a] := Trace.step q0 a (Trace.stop q1)
example : Trace M false q0 [b] := Trace.step q0 b (Trace.stop qFail)
example : Trace M false q0 [a, b, c] := Trace.step q0 a (Trace.step q1 b (Trace.step q2 c (Trace.stop qFail)))

example : G [c] := Sum.inr (PLift.up rfl)
example : G [a, b] := by
  apply Sum.inl

  let s : Splitting [a, b] := {
    left := [a]
    right := [b]
    eq := rfl
  }

  exact ⟨s, PLift.up rfl, PLift.up rfl⟩

def cToTrace : ＂ c ＂ ⊢ Trace M true q0 := by
  intro w p
  have h : w = [c] := PLift.down p
  rw [h]
  exact Trace.step q0 c (Trace.stop q2)

def abToTrace : ＂ a ＂ ⊗ ＂ b ＂ ⊢ Trace M true q0 := by
  intro w p
  rcases p with ⟨s, pa, pb⟩

  have h₁ : s.left = [a] := PLift.down pa
  have h₂ : s.right = [b] := PLift.down pb

  have h : w = [a, b] := by
    rw [s.eq, h₁, h₂]
    rfl

  rw [h]
  exact Trace.step q0 a (Trace.step q1 b (Trace.stop q2))


def completeness : G ⊢ Trace M true q0 := sumElim abToTrace cToTrace

theorem noAcceptFromFail (w : List Alphabet) :
    Trace M true qFail w → False := by
  induction w with
  | nil =>
    intro t
    generalize h : true = b at t
    cases t
    cases h
  | cons x xs ih =>
    intro t
    generalize h : true = b at t
    cases t with
    | step q _ rest =>
      rw [← h] at rest
      exact ih rest

theorem acceptFromQ2 (w : List Alphabet) : Trace M true q2 w → w = [] := by
  intro t
  generalize h : true = b at t
  cases t with
  | stop => rfl
  | step _ x rest =>
    rw [← h] at rest
    exact False.elim (noAcceptFromFail _ rest)

theorem acceptFromQ1 (w : List Alphabet) :
    Trace M true q1 w → w = [b] := by
  intro t
  generalize h : true = result at t
  cases t with
  | stop =>
    cases h
  | step _ x rest =>
    rw [← h] at rest
    cases x with
    | a =>
      exact False.elim (noAcceptFromFail _ rest)
    | b =>
      have h₂ := acceptFromQ2 _ rest
      rw [h₂]
    | c =>
      exact False.elim (noAcceptFromFail _ rest)

def soundness : Trace M true q0 ⊢ G := by
  intro w t
  generalize h : true = result at t
  cases t with
  | stop =>
    cases h

  | step _ x rest =>
    rw [← h] at rest
    cases x with

    | a =>
      have h₁ := acceptFromQ1 _ rest
      rw [h₁]
      exact Sum.inl ⟨⟨[a], [b], rfl⟩, PLift.up rfl, PLift.up rfl⟩

    | b =>
      exact False.elim (noAcceptFromFail _ rest)

    | c =>
      have h₂ := acceptFromQ2 _ rest
      rw [h₂]
      exact Sum.inr (PLift.up rfl)

def traceEquivG : Trace M true q0 ≈ G where
  forward := soundness
  backward := completeness

def myParser : Parser G (Trace M false M.init) :=
  Parser.transport (accTraceParser M M.init) traceEquivG

end SimpleDFA
