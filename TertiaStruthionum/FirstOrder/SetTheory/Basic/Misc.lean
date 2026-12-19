module

public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Language
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding

/-!
# Coding of the language of set theory
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Language.Set

instance : Language.Primcodable ℒₛₑₜ where
  func := (Primrec.const 0).to₂.of_eq fun _ _ ↦ by simp [Encodable.decode]
  rel := by
    have h : Primrec fun p : ℕ × ℕ ↦ if p.1 = 2 ∧ p.2 < 2 then p.2 + 1 else 0 := by primrec
    refine h.of_eq ?_
    rintro ⟨k, e⟩
    match k, e with
    |     0,     _ => simp [Encodable.decode]
    |     1,     _ => simp [Encodable.decode]
    |     2,     0 => rfl
    |     2,     1 => rfl
    |     2, _ + 2 => simp [Encodable.decode]
    | _ + 3,     _ => simp [Encodable.decode]

lemma mem_range_encode_rel_iff {k r : ℕ} :
    r ∈ Set.range (Encodable.encode : (ℒₛₑₜ).Rel k → ℕ) ↔ (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1) := by
  constructor
  · rintro ⟨r, rfl⟩
    match k, r with
    | 2, .eq => simp; rfl
    | 2, .mem => simp; rfl
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.eq, rfl⟩
    · exact ⟨.mem, rfl⟩

instance : (ℒₛₑₜ).LORDefinable where
  func := .mkSigma “k f. ⊥”
  rel := .mkSigma “k r. (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1)”
  func_iff {k c} := by simp
  rel_iff {k c} := by simpa [models_iff] using! mem_range_encode_rel_iff

def relEquivFinTwo : (k : ℕ) × (ℒₛₑₜ).Rel k ≃ Fin 2 where
  toFun
    | ⟨2, .eq⟩ => 0
    | ⟨2, .mem⟩ => 1
  invFun
    | 0 => ⟨2, .eq⟩
    | 1 => ⟨2, .mem⟩
  left_inv
    | ⟨2, .eq⟩ => rfl
    | ⟨2, .mem⟩ => rfl
  right_inv
    | 0 => rfl
    | 1 => rfl

instance : Language.Finite ℒₛₑₜ where
  func := Fintype.ofIsEmpty
  rel := Fintype.ofEquiv (Fin 2) relEquivFinTwo.symm

end FFL.FirstOrder.Language.Set
