import Grammar.Term

namespace Grammar

def sum {α : Type} (A B : Grammar α) : Grammar α :=
  fun w => Sum (A w) (B w)

-- Lean's built-in Sum uses infixr:30 for ⊕ (Init/Core.lean:216).
infixr:30 " ⊕ " => sum

def inl {α : Type} {A B : Grammar α} : A ⊢ (A ⊕ B) :=
  fun _ p => Sum.inl p

def inr {α : Type} {A B : Grammar α} : B ⊢ (A ⊕ B) :=
  fun _ p => Sum.inr p

def sumElim {α : Type} {A B C : Grammar α}
    (f : A ⊢ C)
    (g : B ⊢ C) :
    (A ⊕ B) ⊢ C :=
    fun w => Sum.elim (f w) (g w)

end Grammar
