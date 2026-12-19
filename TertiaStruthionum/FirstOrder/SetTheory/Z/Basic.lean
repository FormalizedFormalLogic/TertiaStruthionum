module

public import Foundation.FirstOrder.SetTheory.Z.Basic
public import TertiaStruthionum.FirstOrder.SetTheory.BST.Basic
public import TertiaStruthionum.FirstOrder.SetTheory.Schemata

/-!
# Recursive enumerability of Zermelo set theory
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

instance : 𝗭.RE := .add inferInstance inferInstance

instance : 𝗔𝗖.RE := .ofFinite <| Set.finite_singleton _

end FFL.FirstOrder.SetTheory
