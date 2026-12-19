module

public import AlphaCentauri.FirstOrder.LK.Interpretation.Undecidability
public import TertiaStruthionum.FirstOrder.Arithmetic.PA.Undecidability
public import TertiaStruthionum.FirstOrder.SetTheory.Z.Basic
public import TertiaStruthionum.FirstOrder.SetTheory.Z.InterpretationOfPeano

/-!
# Incompleteness of Zermelo set theory
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

open FFL.Entailment

theorem Zermelo.incomplete (h : Consistent 𝗭) : Incomplete 𝗭 :=
  have := h
  interpretationOfPeano.incomplete

end FFL.FirstOrder.SetTheory
