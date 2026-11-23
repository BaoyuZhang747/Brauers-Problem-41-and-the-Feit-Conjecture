import Feit.CoefficientNormalIntertwinersR2
import Feit.CharacterFieldMultiplicityR12

-- Diagnostic only: exact native telescopes for the one remaining
-- common-space conversion. No theorem or result credit is claimed.
set_option pp.explicit true
set_option pp.universes true
set_option pp.maxSteps 20000
#check @Feit.CharacterFieldMultiplicityR12.irreducible_of_irr_character
#check @Feit.coordinateScalarExtension
#check @Feit.Irr.ofOrdinary
#check @Feit.Irr.coe_ofOrdinary
#print Feit.CharacterFieldMultiplicityR12.irreducible_of_irr_character
