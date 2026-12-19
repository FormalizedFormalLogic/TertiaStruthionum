module

public import AlphaCentauri.FirstOrder.LK.Interpretation.Basic
public import AlphaCentauri.FirstOrder.LK.Interpretation.Undecidability
public import Foundation.FirstOrder.Arithmetic.Schemata
public import TertiaStruthionum.FirstOrder.Arithmetic.PA.Undecidability
public import TertiaStruthionum.FirstOrder.SetTheory.NaturalNumberArithmetic
public import TertiaStruthionum.FirstOrder.SetTheory.Z.Basic

/-!
# Interpretation of `𝗣𝗔` in `𝗭`
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

open DirectTranslation FFL.Entailment

def isNaturalNumber : SetTheorySemisentence 1 := “x. ∃ w, !isω w ∧ x ∈ w”

instance isNaturalNumber.defined {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] :
    ℒₛₑₜ-predicate[V] (· ∈ (ω : V)) via isNaturalNumber := ⟨fun v ↦ by
  simp [isNaturalNumber, ω.defined.iff]⟩

/-- The translation of the language of arithmetic into `𝗭` on `ω`: `0` is `∅`, `1` is
$\{\emptyset\}$, `+` and `*` are `natAdd` and `natMul`, and `<` is `∈`. -/
def omegaTranslation : DirectTranslation 𝗭 ℒₒᵣ where
  domain := ⟨isNaturalNumber⟩
  rel
    | .eq => ⟨“x y. x = y”⟩
    | .lt => ⟨“x y. x ∈ y”⟩
  func
    | .zero => ⟨“z. !isEmpty z”⟩
    | .one => ⟨“z. ∃ e, !isEmpty e ∧ !succ.dfn z e”⟩
    | .add => ⟨natAdd.dfn⟩
    | .mul => ⟨natMul.dfn⟩
  domain_nonempty := by
    apply complete 𝗭
    intro (V : Type) _ _ _
    apply (models_domainNonempty_iff _).mpr
    use 0
    simp [Semiformula.Operator.val, isNaturalNumber.defined.iff]
  func_defined f := by
    apply complete 𝗭
    intro (V : Type) _ _ _
    apply (models_funcDefined_iff _ _).mpr
    intro e he
    have he (i) : e i ∈ (ω : V) := by
      simpa [Semiformula.Operator.val, isNaturalNumber.defined.iff] using he i
    have key {a : V} (ha : a ∈ (ω : V)) : ∃! y : V, y ∈ (ω : V) ∧ y = a :=
      ⟨a, ⟨ha, rfl⟩, fun _ h ↦ h.2⟩
    cases f
    · simpa [Semiformula.Operator.val, isNaturalNumber.defined.iff] using key empty_mem_ω
    · simpa [Semiformula.Operator.val, isNaturalNumber.defined.iff] using
        key (ω_succ_closed empty_mem_ω)
    · simpa [Semiformula.Operator.val, isNaturalNumber.defined.iff, natAdd.defined.iff] using
        key (natAdd_mem_ω (he 0) (he 1))
    · simpa [Semiformula.Operator.val, isNaturalNumber.defined.iff, natMul.defined.iff] using
        key (natMul_mem_ω (he 0) (he 1))
  preserve_eq := by
    apply complete 𝗭
    intro (V : Type) _ _ _
    apply (models_preserveEq_iff _ _).mpr
    simp [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]

namespace omegaTranslation

open Arithmetic

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

@[simp]
lemma dom_iff {x : V} : omegaTranslation.Dom x ↔ x ∈ (ω : V) := by
  simp [DirectTranslation.dom_iff, omegaTranslation, Semiformula.Operator.val,
    isNaturalNumber.defined.iff]

@[simp]
lemma val_mem_ω (x : omegaTranslation.Model V) : (x : V) ∈ (ω : V) := dom_iff.mp x.dom

@[simp]
lemma val_zero (v : Fin 0 → omegaTranslation.Model V) :
    ((Tarski.Structure.func (L := ℒₒᵣ) Language.Zero.zero v : omegaTranslation.Model V) : V) =
      0 := by
  symm
  apply Model.func_iff'.mpr
  constructor
  · simp
  · simp [omegaTranslation, Semiformula.Operator.val, zero_def]

@[simp]
lemma val_one (v : Fin 0 → omegaTranslation.Model V) :
    ((Tarski.Structure.func (L := ℒₒᵣ) Language.One.one v : omegaTranslation.Model V) : V) = 1 := by
  symm
  apply Model.func_iff'.mpr
  constructor
  · simp
  · simp [omegaTranslation, Semiformula.Operator.val]
    rfl

@[simp]
lemma val_add (v : Fin 2 → omegaTranslation.Model V) :
    ((Tarski.Structure.func (L := ℒₒᵣ) Language.Add.add v : omegaTranslation.Model V) : V) =
      natAdd (v 0 : V) (v 1 : V) := by
  symm
  apply Model.func_iff'.mpr
  constructor
  · simp [natAdd_mem_ω]
  · simp [omegaTranslation, Semiformula.Operator.val, natAdd.defined.iff]

@[simp]
lemma val_mul (v : Fin 2 → omegaTranslation.Model V) :
    ((Tarski.Structure.func (L := ℒₒᵣ) Language.Mul.mul v : omegaTranslation.Model V) : V) =
      natMul (v 0 : V) (v 1 : V) := by
  symm
  apply Model.func_iff'.mpr
  constructor
  · simp [natMul_mem_ω]
  · simp [omegaTranslation, Semiformula.Operator.val, natMul.defined.iff]

@[simp]
lemma lt_iff (v : Fin 2 → omegaTranslation.Model V) :
    Tarski.Structure.rel (L := ℒₒᵣ) Language.LT.lt v ↔ (v 0 : V) ∈ (v 1 : V) := by
  rw [Model.rel_iff]
  simp [omegaTranslation, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]

instance models_PeanoMinus : (omegaTranslation.Model V)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  apply Semantics.modelsSet_iff.mpr
  intro σ hσ
  cases hσ
  case equal hφ => exact models_theory_iff.mp inferInstance _ hφ
  all_goals
    simp only [models_iff, Semiformula.eval_all, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.Fin1.eq_one, Fin.isValue, Semiformula.eval_operator, Semiformula.Operator.val,
      Matrix.comp₀, Matrix.comp₂, Semiterm.val_operator, Semiterm.Operator.val, Semiterm.val_bvar,
      Semiterm.val_func, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_app_two, Semiterm.Operator.numeral_zero, Semiterm.Operator.numeral_one,
      Semiterm.Operator.Zero.term_eq, Semiterm.Operator.One.term_eq,
      Semiterm.Operator.Add.term_eq, Semiterm.Operator.Mul.term_eq,
      Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.LT.sentence_eq,
      Semiformula.Operator.LE.sentence_eq, Semiformula.eval_rel, Tarski.Structure.eq_lang,
      Function.comp_apply, ← Model.val_inj_iff, val_zero, val_one, val_add, val_mul, lt_iff,
      natAdd_zero, natMul_zero, natAdd_one, zero_mem_one, mem_irrefl, Model.forall_iff,
      Model.exists_iff, dom_iff, Semiformula.bexsLTSucc, Semiformula.bexsLT, Rew.finitary0,
      Rew.finitary2, Rew.bShift_bvar, Fin.succ_zero_eq_one, Semiformula.eval_bexs,
      LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq,
      LogicalConnective.Prop.arrow_eq, LogicalConnective.Prop.neg_eq, exists_and_left,
      exists_prop, and_imp, implies_true, not_false_eq_true]
  case addAssoc => exact fun x _ y hy z hz ↦ natAdd_assoc x hy hz
  case addComm => exact fun x hx y hy ↦ natAdd_comm hx hy
  case addEqOfLt =>
    intro x hx y hy h
    obtain ⟨z, hz, rfl⟩ := exists_natAdd_eq_of_mem hy h
    exact ⟨z, mem_succ_natAdd hx hz, hz, rfl⟩
  case zeroLe => exact fun x hx ↦ zero_eq_or_zero_mem hx
  case oneLeOfZeroLt => exact fun x hx ↦ one_eq_or_one_mem hx
  case addLtAdd => exact fun x hx y hy z hz ↦ natAdd_mem_natAdd hx hy hz
  case mulOne => exact fun x hx ↦ natMul_one hx
  case mulAssoc => exact fun x hx y hy z hz ↦ natMul_assoc hx hy hz
  case mulComm => exact fun x hx y hy ↦ natMul_comm hx hy
  case mulLtMul => exact fun x hx y hy z hz ↦ natMul_mem_natMul hx hy hz
  case distr => exact fun x hx y hy z hz ↦ natMul_natAdd hx hy hz
  case ltTrans => exact fun x _ y _ z hz hxy hyz ↦ (IsTransitive.nat hz).transitive y hyz x hxy
  case ltTri =>
    intro x hx y hy
    have := IsOrdinal.nat hx
    have := IsOrdinal.nat hy
    exact IsOrdinal.mem_trichotomy (α := x) (β := y)

private lemma val_numeral_zero :
    Semiterm.Operator.val (M := omegaTranslation.Model V) ![] (Semiterm.Operator.numeral ℒₒᵣ 0) =
      ⟨0, by simp⟩ := by
  ext
  simp [Semiterm.Operator.val, Semiterm.Operator.numeral_zero, Semiterm.Operator.Zero.term_eq]

private lemma val_add_numeral_one (x : omegaTranslation.Model V) :
    Semiterm.Operator.val ![x, Semiterm.Operator.val ![] (Semiterm.Operator.numeral ℒₒᵣ 1)]
      (Semiterm.Operator.Add.add (L := ℒₒᵣ)) = ⟨succ x, by simp⟩ := by
  ext
  simp [Semiterm.Operator.val, Semiterm.Operator.numeral_one, Semiterm.Operator.One.term_eq,
    Semiterm.Operator.Add.term_eq]

private lemma models_succInd (φ : Semiformula ℒₒᵣ ℕ 1) :
    (omegaTranslation.Model V)↓[ℒₒᵣ] ⊧ .univCl (succInd φ) := by
  suffices ∀ ε : ℕ → omegaTranslation.Model V, φ.Eval ![⟨0, by simp⟩] ε →
      (∀ x : omegaTranslation.Model V, φ.Eval ![x] ε → φ.Eval ![⟨succ x, by simp⟩] ε) →
        ∀ x, φ.Eval ![x] ε by
    simpa [models_iff, succInd, Semiformula.eval_substs, val_numeral_zero, val_add_numeral_one]
      using this
  intro ε h0 hs
  let P : V → Prop := fun x ↦ (omegaTranslation.translate φ).Eval ![x] fun i ↦ (ε i : V)
  have hP : ℒₛₑₜ-predicate P := ⟨Rew.rewriteMap (fun i ↦ (ε i : V)) ▹ omegaTranslation.translate φ,
    fun v ↦ by
      simp only [P, Semiformula.eval_rewriteMap, id]
      rw [← Matrix.fun_eq_vec_one v]⟩
  have hPiff (x : V) (hx : x ∈ (ω : V)) : P x ↔ φ.Eval ![⟨x, dom_iff.mpr hx⟩] ε := by
    simp only [P]
    rw [← Model.eval_translate_iff]
    apply Iff.of_eq
    congr
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have H := naturalNumber_induction P hP ((hPiff 0 (by simp)).mpr h0)
    fun x hx ih ↦ (hPiff _ (ω_succ_closed hx)).mpr <| hs ⟨x, dom_iff.mpr hx⟩ <| (hPiff x hx).mp ih
  rintro ⟨x, hx⟩
  exact (hPiff x (dom_iff.mp hx)).mp <| H x (dom_iff.mp hx)

instance models_Peano : (omegaTranslation.Model V)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  apply Semantics.ModelsSet.union_iff.mpr
  use inferInstance
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, -, rfl⟩
  exact models_succInd φ

end omegaTranslation

abbrev interpretationOfPeano : 𝗭 ⊳ 𝗣𝗔 where
  trln := omegaTranslation
  interpret_theory σ hσ := by
    apply complete 𝗭
    intro (V : Type) _ _ _
    exact DirectTranslation.models_translate_of_mem hσ

theorem Zermelo.incomplete (h : Consistent 𝗭) : Incomplete 𝗭 :=
  have := h
  interpretationOfPeano.incomplete

end FFL.FirstOrder.SetTheory
