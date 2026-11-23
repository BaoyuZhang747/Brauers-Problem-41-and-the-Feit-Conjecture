import Feit.F4ProductFixedPointsR35
import Feit.F4EqualTorusTraceCoordinatesR35

/-! The original raw trace sum in the actual product fixed-torus coordinates.
The equivalence is the native first-coordinate equivalence, applied to the
torus scheme itself. Opposite transport adds no inversion of the character. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators
namespace Feit.F4OriginalTorusTraceR35
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open F4ProductCycleR35 F4ProductFixedPointsR35 F4EqualTorusStabilizerR35

variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {Tscheme : Grp (Over (Spec (CommRingCat.of k)))} (delta : End Tscheme) (r : ℕ)
  {T : Type} [CommGroup T] [Finite T] (phi : MulAut T)
  (eT : T →* (base k ⟶ Tscheme.X))
  (heT : ∀ t, eT (phi t) = eT t ≫ delta.hom.hom) (hphi : phi^(r+1) = 1)
  (hinj : Function.Injective eT)
  (hexact : ∀ x : base k ⟶ Tscheme.X,
    x ≫ (delta^(r+1)).hom.hom = x → ∃ t, eT t = x)

variable {S K : Type} [Group S] [Group K] [Finite S] [Finite K]
  (a : K →* MulAut S) (b : K →* MulAut Tᵐᵒᵖ)

local instance oppositeFinite : Finite Tᵐᵒᵖ := Finite.of_equiv T MulOpposite.opEquiv
/-- The original normalized sum, with the actual coordinate equivalence constructed. -/
theorem normalized_original_sum (integrand : torus a b → ℂ) :
    letI : Fintype (torus a b) := Fintype.ofFinite _
    letI : Fintype T := Fintype.ofFinite T
    letI : Fintype (fixedPoints k (frobenius Tscheme delta r)) :=
      Fintype.ofEquiv T (fixedEquiv k delta r phi eT heT hphi hinj hexact).toEquiv
    (Nat.card (torus a b) : ℂ)⁻¹ * ∑ z : torus a b, integrand z =
      (Nat.card (fixedPoints k (frobenius Tscheme delta r)) : ℂ)⁻¹ *
        ∑ x : fixedPoints k (frobenius Tscheme delta r),
          integrand (torusEquiv a b
            (MulOpposite.op ((fixedEquiv k delta r phi eT heT hphi hinj hexact).symm x))) := by
  letI : Fintype T := Fintype.ofFinite T
  letI : Fintype (fixedPoints k (frobenius Tscheme delta r)) :=
    Fintype.ofEquiv T (fixedEquiv k delta r phi eT heT hphi hinj hexact).toEquiv
  exact F4EqualTorusTraceCoordinatesR35.normalized_sum_reindex a b
    ((fixedEquiv k delta r phi eT heT hphi hinj hexact).symm.toEquiv.trans
      (MulOpposite.opMulEquiv : T ≃* Tᵐᵒᵖ).toEquiv) integrand

end Feit.F4OriginalTorusTraceR35
