import Feit.E7MixedOriginalQuotientSquareR49
import Feit.CyclicAutomorphismRepresentationR14

/-! The return quotient is constructed from the SAME positive field
coordinate. Its required values are deductions, not an independent
quotient dictionary. This is the literal quotient used with the given X. -/
noncomputable section
namespace Feit.E7MixedOriginalReturnQuotientR49
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
  E7MixedQuotientCocycleR48 E7MixedUpperProjectiveR49

variable {D S : Type*} [Group D] [Group S] (phiS : MulAut S)
  (f : ℕ) [NeZero f] (hperiod : orderOf phiS∣f)
  (act : Cf f→*MulAut D) (H : Subgroup (D ⋊[act] Cf f))

include hperiod in
theorem quotient_generator_period : (generator phiS)^f=1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((generator_order phiS).symm ▸ hperiod)

def returnQuotient : H→*(Ambient phiS)⧸normal phiS :=
  (E7MixedOriginalQuotientSquareR49.fieldCoordinate f (generator phiS)
    (quotient_generator_period phiS f hperiod)).comp
    ((SemidirectProduct.rightHom : (D ⋊[act] Cf f)→*Cf f).comp H.subtype)

theorem returnQuotient_value (x : H) :
    returnQuotient phiS f hperiod act H x=
      (QuotientGroup.mk' (normal phiS) (generatorElement phiS))^x.val.right.toAdd.val := rfl

theorem returnQuotient_base (x : H) (hx : x.val.right=1) :
    returnQuotient phiS f hperiod act H x=1 := by
  change E7MixedOriginalQuotientSquareR49.fieldCoordinate f (generator phiS)
    (quotient_generator_period phiS f hperiod) x.val.right=1
  rw [hx,map_one]

theorem returnQuotient_field (h : H) (hh : h.val.right=fieldGenerator f) :
    returnQuotient phiS f hperiod act H h=
      QuotientGroup.mk' (normal phiS) (generatorElement phiS) := by
  change E7MixedOriginalQuotientSquareR49.fieldCoordinate f (generator phiS)
    (quotient_generator_period phiS f hperiod) h.val.right=generator phiS
  rw [hh,E7MixedOriginalQuotientSquareR49.fieldCoordinate_generator]

#check quotient_generator_period
#check returnQuotient
#check returnQuotient_value
#check returnQuotient_base
#check returnQuotient_field
end Feit.E7MixedOriginalReturnQuotientR49
