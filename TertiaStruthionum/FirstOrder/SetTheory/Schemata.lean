module

public import Foundation.FirstOrder.SetTheory.Schemata
public import TertiaStruthionum.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import TertiaStruthionum.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import TertiaStruthionum.FirstOrder.SetTheory.Basic.Misc

/-!
# Recursive enumerability of the axiom schemata of set theory
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

open Semiformula

lemma computable_separationSchema : Computable Axiom.separationSchema := by
  unfold Axiom.separationSchema
  exact computable_univCl.comp <| computable_all.comp <| computable_ex.comp <|
    computable_all.comp <| computable₂_iff.comp (Computable.const _) <|
      primrec₂_and.to_comp.comp (Computable.const _) (computable_subst _)

lemma computable_replacementSchema : Computable Axiom.replacementSchema := by
  unfold Axiom.replacementSchema bexsMem
  exact computable_univCl.comp <|
    computable₂_imp.comp
      (computable_all.comp <| computable_existsUnique.comp (computable_subst _)) <|
    computable_all.comp <| computable_ex.comp <| computable_all.comp <|
    computable₂_iff.comp (Computable.const _) <| computable_ex.comp <|
      primrec₂_and.to_comp.comp (Computable.const _) (computable_subst _)

instance : 𝗦𝗘𝗣.RE := by
  have : 𝗦𝗘𝗣 = Set.range Axiom.separationSchema := by
    ext σ
    constructor
    · rintro ⟨φ⟩; exact ⟨φ, rfl⟩
    · rintro ⟨φ, rfl⟩; exact .separation φ
  rw [this]
  exact .range computable_separationSchema

instance : 𝗥𝗘𝗣𝗟.RE := by
  have : 𝗥𝗘𝗣𝗟 = Set.range Axiom.replacementSchema := by
    ext σ
    constructor
    · rintro ⟨φ⟩; exact ⟨φ, rfl⟩
    · rintro ⟨φ, rfl⟩; exact .replacement φ
  rw [this]
  exact .range computable_replacementSchema

end FFL.FirstOrder.SetTheory
