import Grammar.Equivalence
import Grammar.Automata.Deterministic

namespace Grammar

structure Parser {α : Type} (A B : Grammar α) where
  run : ∀ w, Sum (A w) (B w)
  disj : ∀ w, A w → B w → False

def accTraceParser {α Q : Type}
    (da : DeterministicAutomaton α Q)
    (q : Q) :
    Parser (Trace da true q) (Trace da false q) where
  run w :=
    match runTrace da q w with
    | ⟨true, t⟩  => Sum.inl t
    | ⟨false, t⟩ => Sum.inr t

  disj := traceDisjoint

def Parser.transport
    {α : Type}
    {A B C : Grammar α}
    (p : Parser A B)
    (e : A ≈ C) :
    Parser C B where

  run w :=
    match p.run w with
    | Sum.inl a => Sum.inl (e.forward w a)
    | Sum.inr b => Sum.inr b

  disj := by
    intro w c b
    exact p.disj w (e.backward w c) b

end Grammar
