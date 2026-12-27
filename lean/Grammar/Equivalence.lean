import Grammar.Term

namespace Grammar

structure WeakEquivalence {α : Type} (A B : Grammar α) where
  forward : A ⊢ B
  backward : B ⊢ A

infix:1 " ≈ " => WeakEquivalence

def WeakEquivalence.refl {α : Type} (A : Grammar α) :
  WeakEquivalence A A :=
{
  forward := id A
  backward := id A
}

def WeakEquivalence.symm
  {α : Type} {A B : Grammar α}
  (e : WeakEquivalence A B) :
  WeakEquivalence B A :=
{
  forward := e.backward
  backward := e.forward
}

def WeakEquivalence.trans
    {α : Type} {A B C : Grammar α}
    (e₁ : WeakEquivalence A B)
    (e₂ : WeakEquivalence B C) :
    WeakEquivalence A C :=
  {
    forward := e₂.forward ∘ᵍ e₁.forward
    backward := e₁.backward ∘ᵍ e₂.backward
  }

end Grammar
