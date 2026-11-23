import Feit.E6OriginalConstituentCharacterR44
import Feit.E6InvolutionCoefficientChoiceR44

/-! The original E6 constituent is afforded over the field selected by its
actual A5 partition. This applies the constructed SAME-range extension with
the proven scalar, and retains its K-model explicitly. The primitive-range
character dictionary and original geometric/source data remain precise inputs.
The count 20/2 concerns the two Hecke-label classes, not minimal fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Feit.E6InvolutionOriginalFieldBoundR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open StandardMatrixProductCornerR2 MatrixComponentRangeR14 E6SameBlockOperatorsR44
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6A5ComponentGenerationR44 E6OriginalBlockDictionaryR44
open E6OriginalConstituentCharacterR44 E6InvolutionCoefficientChoiceR44

private theorem parameter_ne_zero (q : ℕ) (mu : PartitionOf 6) (hq : 1 < q) :
    (q : coefficientField q mu) ≠ 0 := by
  exact_mod_cast (show q ≠ 0 by omega)

private theorem parameter_ne_one (q : ℕ) (mu : PartitionOf 6) (hq : 1 < q) :
    (q : coefficientField q mu) ≠ 1 := by
  exact_mod_cast (show q ≠ 1 by omega)

variable (qNat : ℕ) (mu : PartitionOf 6) (hqNat : 1 < qNat)
  {G I J W Tab : Type*} [Group G] [Finite G]
  (B : Subgroup G) [Fintype B]
  (gamma eta : MulAut G) (gammaB etaB : MulAut B)
  (hGB : ∀ b : B, gamma (b : G) = (gammaB b : G))
  (hEB : ∀ b : B, eta (b : G) = (etaB b : G))
  (theta : B →* (coefficientField qNat mu)ˣ) (hThetaG : ∀ b, theta (gammaB b) = theta b)
  (hThetaE : ∀ b, theta (etaB b) = theta b)


variable (carter : Module.Basis J (coefficientField qNat mu) (IntertwiningMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : (coefficientField qNat mu)))))) (originalRepresentation (weightedAverage B ((fun b : B => (theta b : (coefficientField qNat mu))))))))
  (representative : J → G) (scale : J → (coefficientField qNat mu))
  (hfixed : ∀ w, eta (representative w) = representative w)
  (hoperator : ∀ w, (carter w).toLinearMap = scale w •
    sandwichOperator (weightedAverage B ((fun b : B => (theta b : (coefficientField qNat mu))))) (MonoidAlgebra.single (representative w) (1 : (coefficientField qNat mu))))
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [AddCommGroup W] [Module (coefficientField qNat mu) W]
  (phi : MatrixProduct (K := (coefficientField qNat mu)) n ≃ₐ[(coefficientField qNat mu)] IntertwiningMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : (coefficientField qNat mu)))))) (originalRepresentation (weightedAverage B ((fun b : B => (theta b : (coefficientField qNat mu))))))) (i : I)
  (p : (coefficientField qNat mu)) (hp : p ≠ 0) (hp1 : p ≠ 1)
  (E : CoxeterHeckePresentationR2.TypeA (coefficientField qNat mu) 6 (qNat : coefficientField qNat mu) ⊗[(coefficientField qNat mu)]
    CoxeterHeckePresentationR2.TypeA (coefficientField qNat mu) 2 p →ₐ[(coefficientField qNat mu)] MatrixProduct (K := (coefficientField qNat mu)) n)
  (hE : Function.Surjective E)


variable
  (identityIndex : J) (hidentity : (carter identityIndex).toLinearMap = 1)
  (leftIndex : Fin 5 → J) (hneL : ∀ j, leftIndex j ≠ identityIndex)
  (normL : Fin 5 → (coefficientField qNat mu)ˣ) (hscaleL : ∀ j, scale (leftIndex j) = (normL j : (coefficientField qNat mu)))
  (bL1 bL2 : Fin 5 → B)
  (hrepL : ∀ j, gamma (representative (leftIndex j)) =
    (bL1 j : G) * representative (leftIndex j.rev) * (bL2 j : G))
  (hgeneratorL : ∀ j, ((actionMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : (coefficientField qNat mu)))))) phi.toAlgHom).comp (left E)) (TypeA5FullTwistProductR43.simple (qNat : coefficientField qNat mu) j) =
    (carter (leftIndex j)).toLinearMap)
  (rightIndex : J) (hneR : rightIndex ≠ identityIndex)
  (normR : (coefficientField qNat mu)ˣ) (hscaleR : scale rightIndex = (normR : (coefficientField qNat mu))) (bR1 bR2 : B)
  (hrepR : gamma (representative rightIndex) =
    (bR1 : G) * representative rightIndex * (bR2 : G))
  (hgeneratorR : ((actionMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : (coefficientField qNat mu)))))) phi.toAlgHom).comp (right E)) (CoxeterHeckePresentationR2.generator (coefficientField qNat mu) (CoxeterMatrix.A 1) (fun _ => p) 0) = (carter rightIndex).toLinearMap)
  (sigma : Matrix (n i) (n i) (coefficientField qNat mu) →ₐ[(coefficientField qNat mu)] Module.End (coefficientField qNat mu) W) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab (coefficientField qNat mu) W) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k,
    (1 + ((qNat : coefficientField qNat mu) - 1) • sigma (a5Map (qNat : coefficientField qNat mu) p (componentMap n i (qNat : coefficientField qNat mu) p E)
      (E6ConcreteFullTwistR43.additive (qNat : coefficientField qNat mu) k))) (b t) =
        (qNat : coefficientField qNat mu) ^ cellContent mu (labels t k) • b t)
  (f : ℕ) [NeZero f] (hgamma : gamma ^ 2 = 1) (heta : eta ^ f = 1)
  (hge : Commute gamma eta)

local instance rangeGroup (j : n i) : AddCommGroup (Range (coefficientField qNat mu) B theta n phi i j) :=
  E6OriginalConstituentCharacterR44.rangeAddCommGroup (coefficientField qNat mu) B theta n phi i j

/-- The same nested range has its literal pointwise scalar action. -/
local instance rangeModule (j : n i) : Module (coefficientField qNat mu) (Range (coefficientField qNat mu) B theta n phi i j) := by
  letI : AddCommGroup (PrincipalSpace (K := (coefficientField qNat mu)) (weightedAverage B (fun b : B => (theta b : (coefficientField qNat mu))))) := Submodule.addCommGroup (R := (coefficientField qNat mu)) (M := MonoidAlgebra (coefficientField qNat mu) G) _
  letI : Module (coefficientField qNat mu) (PrincipalSpace (K := (coefficientField qNat mu)) (weightedAverage B (fun b : B => (theta b : (coefficientField qNat mu))))) := Submodule.module (R := (coefficientField qNat mu)) (M := MonoidAlgebra (coefficientField qNat mu) G) _
  letI : AddCommGroup (blockSpace n (originalRepresentation (weightedAverage B (fun b : B => (theta b : (coefficientField qNat mu))))) phi i) := Submodule.addCommGroup (R := (coefficientField qNat mu)) (M := (PrincipalSpace (K := (coefficientField qNat mu)) (weightedAverage B (fun b : B => (theta b : (coefficientField qNat mu)))))) _
  letI : Module (coefficientField qNat mu) (blockSpace n (originalRepresentation (weightedAverage B (fun b : B => (theta b : (coefficientField qNat mu))))) phi i) := Submodule.module (R := (coefficientField qNat mu)) (M := (PrincipalSpace (K := (coefficientField qNat mu)) (weightedAverage B (fun b : B => (theta b : (coefficientField qNat mu)))))) _
  exact Submodule.module (R := (coefficientField qNat mu)) (M := (blockSpace n (originalRepresentation (weightedAverage B (fun b : B => (theta b : (coefficientField qNat mu))))) phi i)) _

local instance rangeDimension (j : n i) : FiniteDimensional (coefficientField qNat mu) (Range (coefficientField qNat mu) B theta n phi i j) :=
  E6OriginalConstituentCharacterR44.rangeFiniteDimensional (coefficientField qNat mu) B theta n phi i j

local instance ambientFinite : Finite (Ambient gamma eta f hgamma heta hge) :=
  E6OriginalConstituentCharacterR44.ambientFinite gamma eta f hgamma heta hge

/-- Precise original constituent, with the actual selected-field model witness. -/
theorem same_original_afforded_extension (j : n i) (chi : OrdinaryIrreducibleCharacter G)
    (hchi : chi.character = (IntegralReduction.baseChange (O := (coefficientField qNat mu)) (k := ℂ)
      (G := G) (M := Range (coefficientField qNat mu) B theta n phi i j)
      (originalRange (coefficientField qNat mu) B theta n phi i j)).character) :
    ∃ Xi : OrdinaryIrreducibleCharacter (Ambient gamma eta f hgamma heta hge),
      (∀ g : G, Xi.character (SemidirectProduct.inl g) = chi.character g) ∧
        Xi.field ≤ coefficientField qNat mu ∧
        Xi.character = (IntegralReduction.baseChange (O := (coefficientField qNat mu)) (k := ℂ)
          (G := Ambient gamma eta f hgamma heta hge)
          (M := Range (coefficientField qNat mu) B theta n phi i j)
          (literalExtension (coefficientField qNat mu) B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu (qNat : coefficientField qNat mu) p (parameter_ne_zero qNat mu hqNat) (parameter_ne_one qNat mu hqNat) hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal (chosenScalar qNat (by omega) mu) (chosenScalar_ne_zero qNat (by omega) mu) (chosenScalar_square qNat (by omega) mu) f hgamma heta hge j)).character :=
  E6OriginalConstituentCharacterR44.same_original_extension (coefficientField qNat mu) B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu (qNat : coefficientField qNat mu) p (parameter_ne_zero qNat mu hqNat) (parameter_ne_one qNat mu hqNat) hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal (chosenScalar qNat (by omega) mu) (chosenScalar_ne_zero qNat (by omega) mu) (chosenScalar_square qNat (by omega) mu) f hgamma heta hge j chi hchi

/-- Exact retained partition census with the corresponding afforded-field bounds.
This does not assert that the special field is strictly larger than Q. -/
theorem actual_label_field_split (q : ℕ) :
    Fintype.card (PartitionOf 6 × Fin 2) = 22 ∧
    Fintype.card {x : PartitionOf 6 × Fin 2 //
      E6InvolutionPartitionExponentsR43.partitionExponent x.1 % 2 = 1} = 2 ∧
    Fintype.card {x : PartitionOf 6 × Fin 2 //
      E6InvolutionPartitionExponentsR43.partitionExponent x.1 % 2 = 0} = 20 ∧
    (∀ x : PartitionOf 6 × Fin 2,
      E6InvolutionPartitionExponentsR43.partitionExponent x.1 % 2 = 1 →
      coefficientField q x.1 = E6FullTwistNormalizationR43.quadraticField q) ∧
    (∀ x : PartitionOf 6 × Fin 2,
      E6InvolutionPartitionExponentsR43.partitionExponent x.1 % 2 = 0 →
      coefficientField q x.1 = ⊥) := original_label_split q

end Feit.E6InvolutionOriginalFieldBoundR44
