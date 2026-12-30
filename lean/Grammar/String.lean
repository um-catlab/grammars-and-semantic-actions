namespace Grammar

abbrev String (α : Type) := List α

structure Splitting {α : Type} (w : String α) where
  left : String α
  right : String α
  eq : w = left ++ right

end Grammar
