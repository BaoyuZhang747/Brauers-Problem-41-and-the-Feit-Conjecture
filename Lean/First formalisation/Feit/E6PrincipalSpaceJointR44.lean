import Feit.E6OriginalAmbientJointR44
import Feit.E6AmbientCommutantR44
import Feit.E6AmbientGraphNormalizationR44

/-! E6 Step 2 on the ORIGINAL K[G]e, with e the weighted Borel average.
Both operators are induced by the original group automorphisms. Their powers,
commutation, covariance and full field-commutant fixation are derived before
restricting to the actual component and standard matrix range. Full ambient
support lines (not selected-component independence), Carter basis/model,
Geck splitting, and seminormal constituent allocation remain precise inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Feit.E6PrincipalSpaceJointR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open StandardMatrixProductCornerR2 MatrixComponentRangeR14 E6SameBlockOperatorsR44
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6A5ComponentGenerationR44 E6OriginalBlockDictionaryR44

section OriginalUnits
variable {K G : Type*} [Field K] [Group G] (B : Subgroup G) [Fintype B]
  (a : MulAut G) (aB : MulAut B) (hB : ∀ b : B, a (b : G) = (aB b : G))
  (theta : B → K) (htheta : ∀ b, theta (aB b) = theta b)

theorem original_unit_power (m : ℕ) (hm : a ^ m = 1) :
    E6AmbientCommutantR44.fieldUnit B a aB hB theta htheta ^ m = 1 := by
  have hp : E6AmbientHeckeFieldR44.fieldOperator B a aB hB theta htheta ^ m = 1 :=
    original_permutation_order (weightedAverage B theta) a
    (weightedAverage_fixed B a aB hB theta htheta) m hm
  change ((LinearMap.GeneralLinearGroup.generalLinearEquiv K
    (PrincipalSpace (K := K) (weightedAverage B theta))).symm
      (E6AmbientHeckeFieldR44.fieldOperator B a aB hB theta htheta)) ^ m = 1
  rw [← map_pow, hp, map_one]

variable (a' : MulAut G) (aB' : MulAut B)
  (hB' : ∀ b : B, a' (b : G) = (aB' b : G))
  (htheta' : ∀ b, theta (aB' b) = theta b)

theorem original_units_commute (haa' : Commute a a') :
    Commute (E6AmbientCommutantR44.fieldUnit B a aB hB theta htheta)
      (E6AmbientCommutantR44.fieldUnit B a' aB' hB' theta htheta') := by
  have h := original_permutations_commute (weightedAverage B theta) a a'
    (weightedAverage_fixed B a aB hB theta htheta)
    (weightedAverage_fixed B a' aB' hB' theta htheta') haa'
  exact h.map (LinearMap.GeneralLinearGroup.generalLinearEquiv K
    (PrincipalSpace (K := K) (weightedAverage B theta))).symm
end OriginalUnits

variable {K G I J W Tab : Type*} [Field K] [Group G]
  (B : Subgroup G) [Fintype B]
  (gamma eta : MulAut G) (gammaB etaB : MulAut B)
  (hGB : ∀ b : B, gamma (b : G) = (gammaB b : G))
  (hEB : ∀ b : B, eta (b : G) = (etaB b : G))
  (theta : B → K) (hThetaG : ∀ b, theta (gammaB b) = theta b)
  (hThetaE : ∀ b, theta (etaB b) = theta b)


variable (carter : Module.Basis J K (IntertwiningMap (originalRepresentation (weightedAverage B theta)) (originalRepresentation (weightedAverage B theta))))
  (representative : J → G) (scale : J → K)
  (hfixed : ∀ w, eta (representative w) = representative w)
  (hoperator : ∀ w, (carter w).toLinearMap = scale w •
    sandwichOperator (weightedAverage B theta) (MonoidAlgebra.single (representative w) (1 : K)))
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [AddCommGroup W] [Module K W]
  (phi : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap (originalRepresentation (weightedAverage B theta)) (originalRepresentation (weightedAverage B theta))) (i : I)
  (mu : PartitionOf 6) (q p : K) (hq : q ≠ 0) (hq1 : q ≠ 1) (hp : p ≠ 0) (hp1 : p ≠ 1)
  (E : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] MatrixProduct (K := K) n)
  (hE : Function.Surjective E)


variable
  (hindL : ∀ j : Fin 5, LinearIndependent K ![((actionMap (originalRepresentation (weightedAverage B theta)) phi.toAlgHom).comp (left E)) (TypeA5FullTwistProductR43.simple q j), (1 : Module.End K (PrincipalSpace (K := K) (weightedAverage B theta)))])
  (hindR : LinearIndependent K ![((actionMap (originalRepresentation (weightedAverage B theta)) phi.toAlgHom).comp (right E)) (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0), (1 : Module.End K (PrincipalSpace (K := K) (weightedAverage B theta)))])
  (hlineL : ∀ j : Fin 5, ∃ a : K,
    ((E6AmbientCommutantR44.fieldUnit B gamma gammaB hGB theta hThetaG)).val * ((actionMap (originalRepresentation (weightedAverage B theta)) phi.toAlgHom).comp (left E)) (TypeA5FullTwistProductR43.simple q j) * ((E6AmbientCommutantR44.fieldUnit B gamma gammaB hGB theta hThetaG)).inv =
      a • ((actionMap (originalRepresentation (weightedAverage B theta)) phi.toAlgHom).comp (left E)) (TypeA5FullTwistProductR43.simple q j.rev))
  (hlineR : ∃ a : K, ((E6AmbientCommutantR44.fieldUnit B gamma gammaB hGB theta hThetaG)).val * ((actionMap (originalRepresentation (weightedAverage B theta)) phi.toAlgHom).comp (right E)) (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0) * ((E6AmbientCommutantR44.fieldUnit B gamma gammaB hGB theta hThetaG)).inv = a • ((actionMap (originalRepresentation (weightedAverage B theta)) phi.toAlgHom).comp (right E)) (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0))
  (sigma : Matrix (n i) (n i) K →ₐ[K] Module.End K W) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab K W) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k,
    (1 + (q - 1) • sigma (a5Map q p (componentMap n i q p E)
      (E6ConcreteFullTwistR43.additive q k))) (b t) =
        q ^ cellContent mu (labels t k) • b t)
  (c : K) (hc : c ≠ 0) (hcq : c ^ 2 = q ^ naturalExponent mu)
  (f : ℕ) [NeZero f] (hgamma : gamma ^ 2 = 1) (heta : eta ^ f = 1)
  (hge : Commute gamma eta)

def extension (e : Matrix (n i) (n i) K) :
    Representation K (Ambient gamma eta f hgamma heta hge)
      (LinearMap.range (blockAction n (originalRepresentation (weightedAverage B theta)) phi i e).toLinearMap) :=
  E6OriginalAmbientJointR44.extension n (originalRepresentation (weightedAverage B theta)) phi i mu q p hq E hE sigma hsigma b labels
    hseminormal c hc hcq gamma eta f hgamma heta hge (E6AmbientCommutantR44.fieldUnit B gamma gammaB hGB theta hThetaG) (E6AmbientCommutantR44.fieldUnit B eta etaB hEB theta hThetaE)
    (E6AmbientGraphNormalizationR44.left_exact (originalRepresentation (weightedAverage B theta)) phi.toAlgHom q p hq hq1 E (E6AmbientCommutantR44.fieldUnit B gamma gammaB hGB theta hThetaG) hindL hlineL)
    (E6AmbientGraphNormalizationR44.right_exact (originalRepresentation (weightedAverage B theta)) phi.toAlgHom q p hp hp1 E (E6AmbientCommutantR44.fieldUnit B gamma gammaB hGB theta hThetaG) hindR hlineR)
    (E6AmbientCommutantR44.full_commutant B eta etaB hEB theta hThetaE
      carter representative scale hfixed hoperator)
    (original_unit_power B gamma gammaB hGB theta hThetaG 2 hgamma)
    (original_unit_power B eta etaB hEB theta hThetaE f heta)
    (original_units_commute B gamma gammaB hGB theta hThetaG eta etaB hEB hThetaE hge)
    (E6AmbientCommutantR44.covariance B gamma gammaB hGB theta hThetaG)
    (E6AmbientCommutantR44.covariance B eta etaB hEB theta hThetaE) e

theorem extension_inl (e : Matrix (n i) (n i) K) (g : G) :
    extension B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      hindL hindR hlineL hlineR sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge e
      (SemidirectProduct.inl g) = (blockAction n (originalRepresentation (weightedAverage B theta)) phi i e).range.toRepresentation g := by
  apply E6OriginalAmbientJointR44.extension_inl

/-- The field generator is literally the original group-algebra permutation. -/
theorem extension_field_original (e : Matrix (n i) (n i) K)
    (x : LinearMap.range (blockAction n (originalRepresentation (weightedAverage B theta)) phi i e).toLinearMap) :
    (extension B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      hindL hindR hlineL hlineR sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x).val.val.val =
        MonoidAlgebra.domCongr K K eta x.val.val.val := by
  have h : (extension B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      hindL hindR hlineL hlineR sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge e
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) x).val.val =
        ((E6AmbientCommutantR44.fieldUnit B eta etaB hEB theta hThetaE)).val x.val.val := by
    apply E6OriginalAmbientJointR44.extension_field_ambient
  exact congrArg Subtype.val h

/-- The literal nested range inherits its pointwise additive group. -/
local instance standardRangeAddCommGroup (j : n i) :
    AddCommGroup (LinearMap.range (blockAction n
      (originalRepresentation (weightedAverage B theta)) phi i (diagonalUnit j)).toLinearMap) := by
  letI : AddCommGroup (PrincipalSpace (K := K) (weightedAverage B theta)) :=
    Submodule.addCommGroup (R := K) (M := MonoidAlgebra K G) _
  letI : AddCommGroup (blockSpace n (originalRepresentation (weightedAverage B theta)) phi i) :=
    Submodule.addCommGroup (R := K)
      (M := PrincipalSpace (K := K) (weightedAverage B theta)) _
  exact Submodule.addCommGroup (R := K)
    (M := blockSpace n (originalRepresentation (weightedAverage B theta)) phi i) _

variable [CharZero K] [Finite G]

theorem standard_extension_absolutely_irreducible (j : n i)
    (L : Type*) [Field L] [Algebra K L] :
    Representation.IsIrreducible (IntegralReduction.baseChange (O := K) (k := L)
      (G := Ambient gamma eta f hgamma heta hge)
      (M := LinearMap.range (blockAction n (originalRepresentation (weightedAverage B theta))
        phi i (diagonalUnit j)).toLinearMap)
      (extension B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
        carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
        hindL hindR hlineL hlineR sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge
        (diagonalUnit j))) := by
  apply E6OriginalAmbientJointR44.standard_extension_absolutely_irreducible

end Feit.E6PrincipalSpaceJointR44
