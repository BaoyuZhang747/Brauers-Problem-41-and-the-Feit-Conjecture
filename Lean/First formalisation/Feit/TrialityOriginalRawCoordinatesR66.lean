import Feit.TrialityOriginalGeometricCoordinatesR58

/-! The SAME original coordinates with literal raw product-map codomains.
Only the retained upper/lower equivalences and the fixed-point transport along
 groupMap_eq_skew are composed. No constant product model or action is built.
The original model/action specialization remains a separate obligation. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalRawCoordinatesR66

open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 CyclicAutomorphismAmbient CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalLowerR47
open TrialityCoprimeOriginalTransportR45 TrialityOriginalGeometricPacketR57
open TrialityOriginalCoprimeOrdinaryR58
open HomogeneousSkewLangTranslationR8 GroupSchemeProductNormalizerR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance


variable {K k : Type} [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))} {i : L ⟶ G}
  {sigma F : End G} {FL tauL : End L} {hFL : FL ≫ i=i ≫ F}
  {y0 : fixedPoints k F} {m : ℕ} {hroot : sigma^m=F}
  {hDomainG : FiniteModelSteinbergR11.Domain K k G sigma}
  [Fintype (fixedPoints k F)] [Finite (fixedPoints k FL)]
  {H : Subgroup (Ambient (fixedAut k G K sigma F
    (commute_of_power k G sigma F m hroot) hDomainG))}
  {theta : Irr (fixedPoints k FL)}
  (d : OriginalGeometricData k G L i sigma F FL tauL hFL y0
    (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)
    H theta m)

local notation "a0" => fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
local notation "N" => normal a0
local notation "E" => (⊤ : Subgroup (Ambient a0 ⧸ N))
local notation "alpha" => action N E d.data.upper
local notation "M" => actualTorus N H E
local notation "b" => lowerAction N H E d.data.upper d.data.upper_mem
local notation "hab" => lowerAction_val N H E d.data.upper d.data.upper_mem
local notation "RN" => EvenDOriginalAmbientFibreR44.normal alpha
local notation "RH" => EvenDOriginalAmbientFibreR44.lower alpha M b hab
local notation "psiG" => TrialityOriginalGeometricActionR57.correctedEnd (hroot:=hroot) d
local notation "psiL" => innerEnd k L d.b.val*tauL


/-- The original upper coordinate in the SAME literal raw product fixed group. -/
def rawUpperEquiv : RN ≃*
    fixedPoints k (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (m-1+1))
      (fun _ => G) (fun _ => G) (HomogeneousQuotientSkewWordR8.predecessor (m-1))
      (HomogeneousQuotientSkewWordR8.ambientStep k (m-1) G (Iso.refl G) psiG)) :=
  (TrialityOriginalGeometricCoordinatesR58.upperEquiv (hroot := hroot) d).trans
    (MulEquiv.subgroupCongr (congrArg (fixedPoints k)
      (HomogeneousQuotientSkewWordR8.groupMap_eq_skew
        k (m-1) G (1 : Aut G) psiG).symm))

/-- The original lower coordinate in the SAME literal raw Levi-product fixed group. -/
def rawLowerEquiv : (RN).subgroupOf RH ≃*
    fixedPoints k (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (m-1+1))
      (fun _ => L) (fun _ => L) (HomogeneousQuotientSkewWordR8.predecessor (m-1))
      (HomogeneousQuotientSkewWordR8.ambientStep k (m-1) L (Iso.refl L) psiL)) :=
  (TrialityOriginalGeometricCoordinatesR58.lowerEquiv (hroot := hroot) d).trans
    (MulEquiv.subgroupCongr (congrArg (fixedPoints k)
      (HomogeneousQuotientSkewWordR8.groupMap_eq_skew
        k (m-1) L (1 : Aut L) psiL).symm))

end Feit.TrialityOriginalRawCoordinatesR66
