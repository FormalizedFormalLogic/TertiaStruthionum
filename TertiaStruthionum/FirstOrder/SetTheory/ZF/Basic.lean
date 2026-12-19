module

public import Foundation.FirstOrder.SetTheory.ZF.Basic
public import TertiaStruthionum.FirstOrder.SetTheory.Z.Basic

/-!
# Recursive enumerability of Zermelo–Fraenkel set theory
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

instance : 𝗭𝗙.RE := .add inferInstance inferInstance

instance : 𝗭𝗙𝗖.RE := .add inferInstance inferInstance

end FFL.FirstOrder.SetTheory
