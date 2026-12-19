module

public import Foundation.FirstOrder.SetTheory.BST.Basic
public import TertiaStruthionum.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-!
# Finiteness of basic set theory
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

lemma BasicSetTheory.finite : Set.Finite 𝗕𝗦𝗧 := by
  apply ((Theory.Eq.finite (L := ℒₛₑₜ)).union <| Set.toFinite
    {“∃ e, !isEmpty e”, “∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y”,
      “∀ x y, ∃ z, ∀ w, w ∈ z ↔ w = x ∨ w = y”, “∀ x, ∃ y, ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w”,
      “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ⊆ x”,
      “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”,
      “∀ x, !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y”}).subset
  rintro σ ⟨⟩ <;> first | exact .inl ‹_› | exact .inr (by tauto)

instance : 𝗕𝗦𝗧.RE := .ofFinite BasicSetTheory.finite

end FFL.FirstOrder.SetTheory
