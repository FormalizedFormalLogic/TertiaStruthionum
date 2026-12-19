module

public import Foundation.FirstOrder.Arithmetic.R0.Undecidability
public import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Essential undecidability of Peano arithmetic
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

instance : Entailment.EssentiallyUndecidable 𝗣𝗔 fun _ ↦ True := .of_weakerThan 𝗥₀ 𝗣𝗔

end FFL.FirstOrder.Arithmetic
