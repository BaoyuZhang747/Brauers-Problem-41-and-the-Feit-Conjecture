import Feit.StandardUnitaryCyclicOuterR7

/-! The actual prime-field automorphism group acts simultaneously on the
original regular GU and original SU through the same matrix coefficient map. -/
noncomputable section
namespace Feit.StandardUnitaryRegularActionR8
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def regularAction : (K≃ₐ[ZMod p]K)→*MulAut (standardGU F K hquad n) where
  toFun tau := StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau.toRingEquiv
  map_one' := by apply MulEquiv.ext; intro g; apply Subtype.ext; apply Units.ext; rfl
  map_mul' tau upsilon := by apply MulEquiv.ext; intro g; apply Subtype.ext; apply Units.ext; rfl

def specialAction : (K≃ₐ[ZMod p]K)→*MulAut (standardSU F K hquad n) where
  toFun tau := StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau.toRingEquiv
  map_one' := by apply MulEquiv.ext; intro g; apply Subtype.ext; apply Units.ext; rfl
  map_mul' tau upsilon := by apply MulEquiv.ext; intro g; apply Subtype.ext; apply Units.ext; rfl

theorem square (q : K≃ₐ[ZMod p]K) (g : standardSU F K hquad n) :
    toGU F K hquad n (specialAction F K hquad n p q g)=
      regularAction F K hquad n p q (toGU F K hquad n g) := by
  apply Subtype.ext
  rfl

theorem projection_action :
    (SourceUnitaryActionOuterR7.projection F K hquad n).comp (specialAction F K hquad n p)=
      StandardUnitaryCyclicOuterR7.coefficientHom F K hquad n p := by
  apply MonoidHom.ext
  intro q
  rfl

end Feit.StandardUnitaryRegularActionR8
