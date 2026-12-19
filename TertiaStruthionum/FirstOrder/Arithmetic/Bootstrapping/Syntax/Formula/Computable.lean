module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import TertiaStruthionum.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding

/-!
# Computability of operations on formulas
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {L : Language} [L.Encodable]
  [L.LORDefinable]

/-- `y` codes the universal closure of the formula coded by `x`. -/
private def IsUnivClOf (x y : V) : Prop :=
  ∃ m ≤ y, ∃ b ≤ y, y = qqAlls b m ∧ IsUFormula L b ∧ shift L b = b ∧ bv L b = m ∧
    subst L (fvarVec m) b = x

private lemma isUnivClOf_quote_iff (φ : Proposition L) (y : ℕ) :
    IsUnivClOf (L := L) (⌜φ⌝ : ℕ) y ↔ y = ⌜φ.univCl'⌝ := by
  constructor
  · rintro ⟨m, -, b, -, rfl, hU, hsh, hbv, hsub⟩
    obtain ⟨β, rfl⟩ := IsSemiformula.sound (hbv ▸ hU.isSemiformula)
    have hfree : β.freeVariables = ∅ := Semiformula.freeVariables_eq_empty_of_shift_eq <|
      (Semiformula.quote_inj_iff (V := ℕ)).mp <| by rw [Semiformula.quote_shift]; exact hsh
    have hβ : β ⇜ (fun i : Fin m ↦ (&↑i : SyntacticTerm L)) = φ :=
      (Semiformula.quote_inj_iff (V := ℕ)).mp <| by
        simpa [hsub] using (subst_fvarVec_quote (V := ℕ) β).symm
    simpa [allClosure_eq_univCl' β hfree hbv, hβ] using (quote_allClosure (V := ℕ) β).symm
  · rintro rfl
    have hs : subst L (fvarVec (0 + φ.fvSup : ℕ))
        (⌜(Rew.fixitr 0 φ.fvSup ▹ φ : Semiproposition L (0 + φ.fvSup))⌝ : ℕ) = ⌜φ⌝ := by
      simpa [quote_subst_fvar_fixitr] using
        subst_fvarVec_quote (V := ℕ) (Rew.fixitr 0 φ.fvSup ▹ φ)
    rw [quote_univCl', natCast_nat]
    exact ⟨_, index_le_qqAlls _ _, _, le_qqAlls _ _, rfl,
      (Semiformula.quote_isSemiformula _).isUFormula, quote_shift_fixitr φ,
      by simp [bv_quote_fixitr], by simpa using hs⟩

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Semiformula

open Arithmetic Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable] [L.Primcodable] {n : ℕ}

lemma computable_neg : Computable fun φ : Semiproposition L n ↦ ∼φ :=
  computable_iff_sigma1_simulate (f := Bootstrapping.neg (V := ℕ) L) (by definability)
    fun φ ↦ by simp [← quote_eq_encode_nat, quote_def]

lemma computable_all : Computable fun φ : Semiproposition L (n + 1) ↦ ∀¹ φ :=
  computable_iff_sigma1_simulate (f := qqAll (V := ℕ)) (by definability)
    fun φ ↦ by simp [← quote_eq_encode_nat]

lemma computable_ex : Computable fun φ : Semiproposition L (n + 1) ↦ ∃¹ φ :=
  computable_iff_sigma1_simulate (f := qqExs (V := ℕ)) (by definability)
    fun φ ↦ by simp [← quote_eq_encode_nat]

lemma computable₂_imp : Computable₂ fun φ ψ : Semiproposition L n ↦ φ 🡒 ψ :=
  (primrec₂_or.to_comp.comp (computable_neg.comp Computable.fst) Computable.snd).of_eq
    fun _ ↦ by simp [imp_eq]

lemma computable₂_iff : Computable₂ fun φ ψ : Semiproposition L n ↦ φ 🡘 ψ :=
  (primrec₂_and.to_comp.comp computable₂_imp
    (computable₂_imp.comp Computable.snd Computable.fst)).of_eq fun _ ↦ by
      simp [LogicalConnective.iff]

lemma computable_subst {m : ℕ} (w : Fin n → SyntacticSemiterm L m) :
    Computable fun φ : Semiproposition L n ↦ φ ⇜ w :=
  computable_iff_sigma1_simulate
    (f := Bootstrapping.subst (V := ℕ) L
      (SemitermVec.val fun i ↦ (⌜w i⌝ : Bootstrapping.Semiterm ℕ L m)))
    (by definability) fun φ ↦ by simp [← quote_eq_encode_nat, quote_def]

lemma computable_existsUnique [L.Eq] : Computable fun φ : Semiproposition L (n + 1) ↦ ∃¹! φ :=
  computable_ex.comp <| primrec₂_and.to_comp.comp (computable_subst _) <|
    computable_all.comp <| computable₂_imp.comp (computable_subst _) (Computable.const _)

lemma computable_univCl : Computable (univCl : Proposition L → Sentence L) := by
  apply Computable.encode_iff.mp
  apply ComputablePred.of_graph_rePred
  have h : REPred fun z : ℕ ↦ IsUnivClOf (V := ℕ) (L := L) (π₁ z) (π₂ z) :=
    rePred_iff_sigma1.mpr (by unfold IsUnivClOf; definability)
  have hc : Computable fun p : Proposition L × ℕ ↦ Nat.pair (Encodable.encode p.1) p.2 :=
    Primrec.to_comp (by primrec)
  refine (h.comp hc).of_eq ?_
  rintro ⟨φ, y⟩
  simpa [← nat_pair_eq, ← quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat, Sentence.quote_def]
    using isUnivClOf_quote_iff φ y

end FFL.FirstOrder.Semiformula
