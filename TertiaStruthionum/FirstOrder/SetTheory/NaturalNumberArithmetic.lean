module

public import Foundation.FirstOrder.SetTheory.NaturalNumberRec

/-!
# Addition and multiplication of natural numbers in Zermelo set theory
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ## Addition -/

def natAddBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := “y x. y = x”
  succ := “y z i x. !succ.dfn y z”

noncomputable def natAddConstruction : NaturalNumberRec.Construction V natAddBlueprint where
  zero := fun v ↦ v 0
  succ := fun _ _ z ↦ succ z
  zero_defined := ⟨fun v ↦ by simp [natAddBlueprint]⟩
  succ_defined := ⟨fun v ↦ succ.defined.eval_iff ![v 0, v 1]⟩

/-- The sum of `m` and `n`, by recursion on `n`. -/
noncomputable def natAdd (m n : V) : V := natAddConstruction.result ![m] n

def natAdd.dfn : SetTheorySemisentence 3 := “z m n. !natAddBlueprint.resultDef z n m”

instance natAdd.defined : ℒₛₑₜ-function₂[V] natAdd via natAdd.dfn := ⟨fun v ↦ by
  simp [natAdd.dfn, natAdd, natAddConstruction.result_defined.iff]
  simp [Matrix.vec_single_eq_const]⟩

instance natAdd.definable : ℒₛₑₜ-function₂[V] natAdd := natAdd.defined.to_definable

@[simp]
lemma natAdd_zero (m : V) : natAdd m 0 = m := by
  simp [natAdd, natAddConstruction]

lemma natAdd_succ (m : V) {n : V} (hn : n ∈ (ω : V)) : natAdd m (succ n) = succ (natAdd m n) := by
  simp [natAdd, natAddConstruction, hn]

/-! ## Natural numbers -/

lemma eq_zero_or_exists_eq_succ {x : V} (hx : x ∈ (ω : V)) :
    x = 0 ∨ ∃ y ∈ (ω : V), x = succ y := by
  revert x
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ => intro x hx _; exact Or.inr ⟨x, hx, rfl⟩

lemma zero_eq_or_zero_mem {x : V} (hx : x ∈ (ω : V)) : 0 = x ∨ 0 ∈ x := by
  revert x
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ =>
    rintro x _ (h | h)
    · simp [h]
    · simp [h, mem_succ_iff]

lemma succ_mem_succ {x y : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) (h : x ∈ y) :
    succ x ∈ succ y := by
  have := IsOrdinal.nat (ω_succ_closed hx)
  have := IsOrdinal.nat hy
  rcases IsOrdinal.mem_trichotomy (α := succ x) (β := y) with h' | h' | h'
  · exact mem_succ_iff.mpr <| Or.inr h'
  · exact mem_succ_iff.mpr <| Or.inl h'
  · rcases mem_succ_iff.mp h' with h' | h'
    · exact absurd (h' ▸ h) (mem_irrefl x)
    · exact absurd h' (mem_asymm h)

lemma one_eq_or_one_mem {x : V} (hx : x ∈ (ω : V)) (h : 0 ∈ x) : 1 = x ∨ 1 ∈ x := by
  rcases eq_zero_or_exists_eq_succ hx with rfl | ⟨y, hy, rfl⟩
  · exact absurd h (mem_irrefl 0)
  rcases zero_eq_or_zero_mem hy with rfl | h'
  · exact Or.inl rfl
  · exact Or.inr <| succ_mem_succ zero_mem_ω hy h'

/-! ## Lemmas about addition -/

lemma natAdd_mem_ω {x y : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) : natAdd x y ∈ (ω : V) := by
  revert y
  apply naturalNumber_induction
  · definability
  case zero => simpa
  case succ =>
    intro y hy ih
    simpa [natAdd_succ x hy] using ω_succ_closed ih

@[simp]
lemma zero_natAdd {x : V} (hx : x ∈ (ω : V)) : natAdd 0 x = x := by
  revert x
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ =>
    intro x hx ih
    simp [natAdd_succ _ hx, ih]

lemma succ_natAdd (x : V) {y : V} (hy : y ∈ (ω : V)) : natAdd (succ x) y = succ (natAdd x y) := by
  revert y
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ =>
    intro y hy ih
    simp [natAdd_succ _ hy, ih]

lemma natAdd_comm {x y : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) : natAdd x y = natAdd y x := by
  revert y
  apply naturalNumber_induction
  · definability
  case zero => simp [hx]
  case succ =>
    intro y hy ih
    simp [natAdd_succ _ hy, succ_natAdd _ hx, ih]

lemma natAdd_assoc (x : V) {y z : V} (hy : y ∈ (ω : V)) (hz : z ∈ (ω : V)) :
    natAdd (natAdd x y) z = natAdd x (natAdd y z) := by
  revert z
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ =>
    intro z hz ih
    simp [natAdd_succ _ hz, natAdd_succ _ (natAdd_mem_ω hy hz), ih]

@[simp]
lemma natAdd_one (x : V) : natAdd x 1 = succ x := by
  rw [show (1 : V) = succ 0 from rfl, natAdd_succ x zero_mem_ω, natAdd_zero]


lemma natAdd_mem_natAdd {x y z : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) (hz : z ∈ (ω : V))
    (h : x ∈ y) : natAdd x z ∈ natAdd y z := by
  revert z
  apply naturalNumber_induction
  · definability
  case zero => simpa
  case succ =>
    intro z hz ih
    simpa [natAdd_succ _ hz] using
      succ_mem_succ (natAdd_mem_ω hx hz) (natAdd_mem_ω hy hz) ih

lemma mem_succ_natAdd {x z : V} (hx : x ∈ (ω : V)) (hz : z ∈ (ω : V)) :
    z ∈ succ (natAdd x z) := by
  revert z
  apply naturalNumber_induction
  · definability
  case zero =>
    rcases zero_eq_or_zero_mem hx with h | h
    · simp [← h]
    · simp [mem_succ_iff, h]
  case succ =>
    intro z hz ih
    simpa [natAdd_succ _ hz] using
      succ_mem_succ hz (ω_succ_closed (natAdd_mem_ω hx hz)) ih

lemma exists_natAdd_eq_of_mem {x y : V} (hy : y ∈ (ω : V)) (h : x ∈ y) :
    ∃ z ∈ (ω : V), natAdd x z = y := by
  revert y
  apply naturalNumber_induction
  · definability
  case zero => simp [zero_def]
  case succ =>
    intro y hy ih h
    rcases mem_succ_iff.mp h with rfl | h
    · exact ⟨1, one_mem_ω, natAdd_one x⟩
    · obtain ⟨z, hz, rfl⟩ := ih h
      exact ⟨succ z, ω_succ_closed hz, natAdd_succ x hz⟩

/-! ## Multiplication -/

def natMulBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := “y x. !isEmpty y”
  succ := “y z i x. !natAdd.dfn y z x”

noncomputable def natMulConstruction : NaturalNumberRec.Construction V natMulBlueprint where
  zero := fun _ ↦ ∅
  succ := fun v _ z ↦ natAdd z (v 0)
  zero_defined := ⟨fun v ↦ by simp [natMulBlueprint]⟩
  succ_defined := ⟨fun v ↦ by simp [natMulBlueprint, natAdd.defined.iff]⟩

/-- The product of `m` and `n`, by recursion on `n`. -/
noncomputable def natMul (m n : V) : V := natMulConstruction.result ![m] n

def natMul.dfn : SetTheorySemisentence 3 := “z m n. !natMulBlueprint.resultDef z n m”

instance natMul.defined : ℒₛₑₜ-function₂[V] natMul via natMul.dfn := ⟨fun v ↦ by
  simp [natMul.dfn, natMul, natMulConstruction.result_defined.iff]
  simp [Matrix.vec_single_eq_const]⟩

instance natMul.definable : ℒₛₑₜ-function₂[V] natMul := natMul.defined.to_definable

@[simp]
lemma natMul_zero (m : V) : natMul m 0 = 0 := by
  simp only [natMul, NaturalNumberRec.Construction.result_zero]
  rfl

lemma natMul_succ (m : V) {n : V} (hn : n ∈ (ω : V)) :
    natMul m (succ n) = natAdd (natMul m n) m := by
  simp [natMul, natMulConstruction, hn]

/-! ## Lemmas about multiplication -/

lemma natMul_mem_ω {x y : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) : natMul x y ∈ (ω : V) := by
  revert y
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ =>
    intro y hy ih
    simpa [natMul_succ x hy] using natAdd_mem_ω ih hx

@[simp]
lemma zero_natMul {x : V} (hx : x ∈ (ω : V)) : natMul 0 x = 0 := by
  revert x
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ =>
    intro x hx ih
    simp [natMul_succ _ hx, ih]

lemma succ_natMul {x y : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) :
    natMul (succ x) y = natAdd (natMul x y) y := by
  revert y
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ =>
    intro y hy ih
    have hxy := natMul_mem_ω hx hy
    rw [natMul_succ _ hy, natMul_succ _ hy, ih, natAdd_succ _ hx, natAdd_succ _ hy,
      natAdd_assoc _ hy hx, natAdd_assoc _ hx hy, natAdd_comm hx hy]

lemma natMul_comm {x y : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) : natMul x y = natMul y x := by
  revert y
  apply naturalNumber_induction
  · definability
  case zero => simp [hx]
  case succ =>
    intro y hy ih
    rw [natMul_succ _ hy, succ_natMul hy hx, ih]

lemma natMul_one {x : V} (hx : x ∈ (ω : V)) : natMul x 1 = x := by
  rw [show (1 : V) = succ 0 from rfl, natMul_succ x zero_mem_ω, natMul_zero, zero_natAdd hx]

lemma natMul_natAdd {x y z : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) (hz : z ∈ (ω : V)) :
    natMul x (natAdd y z) = natAdd (natMul x y) (natMul x z) := by
  revert z
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ =>
    intro z hz ih
    rw [natAdd_succ _ hz, natMul_succ _ (natAdd_mem_ω hy hz), natMul_succ _ hz, ih,
      natAdd_assoc _ (natMul_mem_ω hx hz) hx]

lemma natMul_assoc {x y z : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) (hz : z ∈ (ω : V)) :
    natMul (natMul x y) z = natMul x (natMul y z) := by
  revert z
  apply naturalNumber_induction
  · definability
  case zero => simp
  case succ =>
    intro z hz ih
    rw [natMul_succ _ hz, natMul_succ _ hz, ih, natMul_natAdd hx (natMul_mem_ω hy hz) hy]

lemma natMul_mem_natMul {x y z : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) (hz : z ∈ (ω : V))
    (h : x ∈ y) (hz₀ : 0 ∈ z) : natMul x z ∈ natMul y z := by
  rcases eq_zero_or_exists_eq_succ hz with rfl | ⟨z, hz, rfl⟩
  · exact absurd hz₀ (mem_irrefl 0)
  revert z
  apply naturalNumber_induction
  · definability
  case zero =>
    rw [show succ (0 : V) = 1 from rfl, natMul_one hx, natMul_one hy]
    exact fun _ _ ↦ h
  case succ =>
    intro z hz ih _ _
    have hz' := ω_succ_closed hz
    have hxz := natMul_mem_ω hx hz'
    have hyz := natMul_mem_ω hy hz'
    have h₁ : natAdd (natMul x (succ z)) x ∈ natAdd (natMul y (succ z)) x :=
      natAdd_mem_natAdd hxz hyz hx (ih hz' (by simpa [mem_succ_iff] using zero_eq_or_zero_mem hz))
    have h₂ : natAdd (natMul y (succ z)) x ∈ natAdd (natMul y (succ z)) y := by
      rw [natAdd_comm hyz hx, natAdd_comm hyz hy]
      exact natAdd_mem_natAdd hx hy hyz h
    rw [natMul_succ _ hz', natMul_succ _ hz']
    exact IsTransitive.nat (natAdd_mem_ω hyz hy) |>.transitive _ h₂ _ h₁

end FFL.FirstOrder.SetTheory
