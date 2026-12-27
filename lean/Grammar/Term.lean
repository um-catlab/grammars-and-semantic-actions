import Grammar.Base

namespace Grammar

abbrev Term {α : Type} (A B : Grammar α) := ∀ w, A w → B w

infix:1 " ⊢ " => Term

def id {α : Type} (A : Grammar α) : A ⊢ A :=
  fun _ p => p

def comp {α : Type} {A B C : Grammar α}
    (g : B ⊢ C)
    (f : A ⊢ B) :
    A ⊢ C := fun w p => g w (f w p)

infixr:9 " ∘ᵍ " => comp

end Grammar
