module

public import TertiaStruthionum.FirstOrder.SetTheory.Z.InterpretationOfPeano
public import TertiaStruthionum.FirstOrder.SetTheory.ZF.Basic

/-!
# Incompleteness of Zermelo–Fraenkel set theory
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

open FFL.Entailment

theorem ZermeloFraenkel.incomplete (h : Consistent 𝗭𝗙) : Incomplete 𝗭𝗙 :=
  have := h
  (interpretationOfPeano.ofWeakerThanLeft (T' := 𝗭𝗙)).incomplete

theorem ZermeloFraenkelChoice.incomplete (h : Consistent 𝗭𝗙𝗖) : Incomplete 𝗭𝗙𝗖 :=
  have := h
  (interpretationOfPeano.ofWeakerThanLeft (T' := 𝗭𝗙𝗖)).incomplete

end FFL.FirstOrder.SetTheory
