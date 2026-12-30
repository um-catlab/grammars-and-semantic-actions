import Grammar.Base

namespace Grammar

def literal {α : Type} (c : α) : Grammar α :=
  fun w => PLift (w = [c])

notation:max "＂" c:max "＂" => literal c

end Grammar
