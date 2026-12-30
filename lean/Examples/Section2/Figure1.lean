import Grammar
open Grammar

inductive Alphabet : Type where
  | a
  | b
  | c

open Alphabet

def f : ＂ a ＂ ⊗ ＂ b ＂ ⊢ ＂ a ＂ ⊗ ＂ b ＂ ⊕ ＂ c ＂ :=
  inl
