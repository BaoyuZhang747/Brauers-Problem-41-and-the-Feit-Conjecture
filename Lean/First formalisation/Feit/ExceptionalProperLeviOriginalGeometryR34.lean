import Feit.ExceptionalProperLeviOriginalHeaderR35
import Feit.HomogeneousLangGeometryR8
import Feit.HomogeneousLangFiberProductActionR8
import Feit.HomogeneousSkewOriginalSemidirectR8

/-! Fixed original quotient geometry and its native cyclic-product action.
The same canonical intersection orbit is used by geometry and action.
The precise ordinary-series clauses and derived comparison feed this assembly;
the geometry and fibre-product action are the named native constructions. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ExceptionalProperLeviOriginalGeometryR34
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 CyclicEndomorphismFixedR8
open CyclicQuotientActionExtension CategoricalSkewAmbientActionR8
open CategoricalSkewAmbientCommutationR8 CategoricalSkewRadicalActionR8
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open CyclicAutomorphismAmbient ClassicalCompactSupportInterfaceR8

variable (k : Type) [Field k] [IsAlgClosed k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {S : Type} [Group S] [Fintype S] (phi : MulAut S) (chi : Irr S) (L : Subgroup S)
local notation "selected" => phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
local notation "N" => normal selected
local notation "B" => CyclicLiftQuotientR14.carrier selected L 1
local notation "M" => Subgroup.subgroupOf N B
local notation "finiteAction" => SkewLeviFiberProduct.action N B

variable {U G J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G)
variable (b : (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) (K : (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) →* Aut G) (sU : (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) → Aut U)
  (hsU : ∀ h, i ≫ (K h).hom = (sU h).hom ≫ i) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) b) = r + 1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) b) = ⊤)
  (psi : End G)
  (hpsi : ∀ h, (K h).hom ≫ psi = psi ≫ (K (conjugationAction (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) b h)).hom)
local notation "PG" => product G (r + 1)
local notation "PU" => product U (r + 1)
local notation "inc" => productMap i (r + 1)
local notation "Phi" => skewEnd G (K (powerElement M b)) psi (r + 1)
variable (j : J ⟶ (product G (r + 1)))
  (hi : IsClosedImmersion ((productMap i (r + 1))).hom.hom.left) [hj : IsClosedImmersion j.hom.hom.left]
  (hft : LocallyOfFiniteType ((product G (r + 1))).X.hom) (hqc : QuasiCompact ((product G (r + 1))).X.hom)
  (haff : IsAffine ((product G (r + 1))).X.left) (hred : IsReduced ((product G (r + 1))).X.left)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1))) (T : QuotientData k (product G (r + 1)) J j)
  (step : (product U (r + 1)) ⟶ J) (hstep : (productMap i (r + 1)) ≫ (skewEnd G (K (powerElement (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) b)) psi (r + 1)) = step ≫ j)
variable (hImage : ((productMap i (r + 1)) ≫ (skewEnd G (K (powerElement (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) b)) psi (r + 1))).hom.hom.left.ker = j.hom.hom.left.ker)
local notation "W" => intersectionQuotient k inc j hi hj hft hqc haff hQuotient
local notation "orbit" => canonicalOrbit k inc j hi hj hft hqc haff hQuotient Q T
local notation "ho" => canonicalOrbit_square k inc j hi hj hft hqc haff hQuotient Q T
local notation "X" => HomogeneousLangGeometryR8.geometry k inc j hi hj hft hqc haff hred hQuotient hOrbit Q T Phi step hstep

variable (eta : (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) →* (base k ⟶ G.X)) (F : End G)
  (hF : ∀ n, eta n ≫ F.hom.hom = eta n)
  (hpower : (psi ^ (r + 1) : End G) = F ≫ (K (powerElement (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) b)).hom)
variable (hK : ∀ (h : (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1))) n, eta n ≫ (K h).hom.hom.hom = eta ((SkewLeviFiberProduct.action (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) h n))
  (hb : ∀ n, eta n ≫ psi.hom.hom = eta ((SkewLeviFiberProduct.action (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L 1)) b n))
local notation "etaT" => HomogeneousSkewOriginalPointCovarianceR8.tuple k r G psi eta
local notation "c" => ambientAction G M b K r horder hgen
local notation "cU" => radicalRestriction i M b K sU hsU r horder hgen
local notation "hcU" => radical_square i M b K sU hsU r horder hgen
local notation "hcF" => ambient_commutes G M b K r horder hgen psi hpsi
local notation "cJ" => HomogeneousLangImageActionR8.targetRestriction k inc j Phi hImage c cU hcU hcF
local notation "hcJ" => HomogeneousLangImageActionR8.target_square k inc j Phi hImage c cU hcU hcF
local notation "hcov" => HomogeneousSkewOriginalPointCovarianceR8.covariance k r G psi eta finiteAction M b K horder hgen hK hb
local notation "htF" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed k M b K r psi eta F hF hpower
local notation "act" => HomogeneousLangFiberProductActionR8.action k inc j Q T W orbit ho Phi step hstep N B etaT c cU cJ hcU hcJ hcov htF hcF

/-- The named original geometry/action and precise raw clauses form the dictionary. -/
theorem rawOriginalData_of_original_quotients
    (p : ℕ) (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (N → cyclotomicClosure))
    (series : Set (Irr M)) (s d : ℕ)
    (hInt : IntegerTraceInput C)
    (hOrder : (Nat.card L).factorization p < (Nat.card S).factorization p)
    (hSigned : ∃! theta : Irr M, theta ∈ series ∧ ∀ n,
      normalCharacter selected chi n = ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hSeries : ∀ (a : B) (theta : Irr M), theta ∈ series →
      Irr.domainConjugate (conjugationAction M a) theta ∈ series)
    (hCovariance : ∀ (a : B) (theta : Irr M), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction M a) theta).closureValue n =
        R theta.closureValue (conjugationAction N a.val n))
    (hGalois : ∀ (theta : Irr M), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n = tau (R theta.closureValue n))
    (hComparison : ∀ (theta : Irr M), theta ∈ series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C X ell act
          (VirtualDiagonalCentralizer.normalProductInclusion N B x)) (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ)) :
    ExceptionalProperLeviOriginalConclusionR34.RawOriginalData phi chi L k p := by
  exact ⟨C, X, ell, act, R, series, s, d, hInt, hOrder,
    hSigned, hSeries, hCovariance, hGalois, hComparison⟩

end Feit.ExceptionalProperLeviOriginalGeometryR34
