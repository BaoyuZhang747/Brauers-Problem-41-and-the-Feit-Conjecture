import Feit.LinearCharacterGalois

/-! Metadata-only check of the APIs actually loaded by the unchanged NEW67
environment. No theorem, axiom, instance or definition is introduced. -/
set_option Elab.async false
set_option pp.explicit true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.width 160
#check @MulEquiv.orderOf_eq
#check @orderOf_injective
#check @Feit.LinearCharacterGalois.coefficientAut
#check @MulEquiv.toMonoidHom
