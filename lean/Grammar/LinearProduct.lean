import Grammar.Base

namespace Grammar

def linearProduct {α : Type} (A B : Grammar α) : Grammar α :=
  fun w => Σ s : Splitting w, A s.left × B s.right

infixr:40 " ⊗ " => linearProduct

end Grammar
