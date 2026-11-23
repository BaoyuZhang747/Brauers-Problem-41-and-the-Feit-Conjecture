import Feit.CarterOriginalCommutantInterfaceR25
import Feit.CarterGammaReflectionParameterR25

/-! Published normalized Hecke generators on the SAME original induced space.

Carter 10.1.4 (p. 308) defines B_w on the induced-function model by the
averaged theta operator followed by the source intertwiner. Opening 10.8 and
10.8.2--10.8.5 (pp. 341--347) normalize that supported basis and prove the
positive quadratic and honest braid relations. The square roots in this
complex construction need not be rational. Geck--Malle 3.1.28--3.1.29 identify
the same wall parameter with its oriented rank-one degree ratio; 3.2.5 gives
the separately recorded positive integral q-powers in its stated scope.

This predicate has no asserted inhabitant. Its source interpretation requires
the SAME finite rational-point group, root/BN datum, Levi, irreducible cuspidal
rho, Gamma simple reflections and coinduced functions. Arbitrary abstract
StructuralDomain data do not supply that external U identification. The
connected-centre/full-reflection and field-cardinality inputs remain separate.
No rational sqrt(q), Hermitian assertion, scalar, norm or extension conclusion
is included. The original parameter and operator families are prescribed.
-/
noncomputable section
namespace Feit.CarterOriginalNormalizedHeckeInputR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaWordMinimumR17
open CarterCoefficientSupportSpaceR16 CoxeterHeckePresentationR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))

local notation "R" => CarterOriginalCommutantInterfaceR25.action
  C (standardGeometry C hgeo) J hJ rho
local notation "Z" => CarterOriginalBaseFactProposalsR14.standardInflated
  C (standardGeometry C hgeo) J hJ rho
local notation "s" => simple C hBN hroot hgeo longest J rho T hT
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C hBN hroot hgeo longest J rho T hT hlin

/-- The precise supported positive family from the published HC construction.
Source scope and its interpretation on the named original objects remain
external; this definition neither selects a new family nor supplies a proof. -/
def NormalizedSupportedFamily (A : T → IntertwiningMap R R) (param : T → ℚ) : Prop :=
  (∀ i, A i ∈ supportSpace (C.parabolic b J) Z (C.representative (s i))) ∧
  (∀ i, A i ≠ 0) ∧
  (∀ i, 1 < param i) ∧
  (∀ i, (A i).toLinearMap * (A i).toLinearMap =
    ((param i : ℂ) - 1) • (A i).toLinearMap + (param i : ℂ) • 1) ∧
  (∀ i, LinearIndependent ℂ ![(A i).toLinearMap, 1]) ∧
  (∀ i j, word (fun a => (A a).toLinearMap) (CoxeterSystem.braidWord M i j) =
    word (fun a => (A a).toLinearMap) (CoxeterSystem.braidWord M j i))

end Feit.CarterOriginalNormalizedHeckeInputR28
