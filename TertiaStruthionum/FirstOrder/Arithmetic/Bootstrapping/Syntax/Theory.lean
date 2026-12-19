module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-!
# Recursively enumerable theories
-/

@[expose] public section

namespace FFL.FirstOrder.Theory.RE

variable {L : Language} [L.Encodable] [L.Primcodable]

lemma range {α : Type*} [Primcodable α] {f : α → Sentence L} (hf : Computable f) :
    Theory.RE (Set.range f) :=
  ⟨(((PrimrecPred.computablePred (Primrec.eq.comp Primrec.fst Primrec.snd)).to_re.comp
    ((hf.comp Computable.snd).pair Computable.fst)).projection).of_eq fun σ ↦ by simp⟩

end FFL.FirstOrder.Theory.RE
