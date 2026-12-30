import Grammar.Base

namespace Grammar

abbrev Term {α : Type} (A B : Grammar α) :=
  ∀ w, A w → B w

infix:1 " ⊢ " => Term

end Grammar
