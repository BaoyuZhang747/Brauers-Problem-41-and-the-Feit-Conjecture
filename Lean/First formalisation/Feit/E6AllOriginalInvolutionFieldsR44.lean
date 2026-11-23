import Feit.E6InvolutionOriginalFieldBoundR44
import Feit.E6OriginalSeriesExhaustionR44

/-! Split E6 Step 2 on every ORIGINAL constituent. Raw source data contains
only the inducing character, Carter/Hecke/component/seminormal dictionaries
and original representative actions. The normal-range character identity
identifies the SAME original constituent. Extensions and field bounds are
derived, then transported through the actual 22-constituent exhaustion.
The two classes count labels, not necessarily distinct coefficient fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Feit.E6AllOriginalInvolutionFieldsR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open StandardMatrixProductCornerR2 MatrixComponentRangeR14 E6SameBlockOperatorsR44
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6A5ComponentGenerationR44 E6OriginalBlockDictionaryR44
open E6OriginalConstituentCharacterR44 E6InvolutionCoefficientChoiceR44
open E6OriginalSeriesExhaustionR44

set_option maxHeartbeats 800000 in
set_option diagnostics true in
/-- A source record only: no extension, corrected-operator, irreducibility,
character-field, or afforded-field conclusion is a field. -/
structure RawSource (K : IntermediateField ℚ ℂ) (mu : PartitionOf 6) (q : K)
    {G I J W Tab : Type*} [Group G] [Finite G]
    (B : Subgroup G) [Fintype B] (gamma eta : MulAut G) (gammaB etaB : MulAut B)
    (thetaOriginal : B →* ℚˣ)
    [Fintype I] [DecidableEq I] (n : I → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [AddCommGroup W] [Module K W] where
  theta : B →* Kˣ
  theta_original : ∀ b, (theta b : K) = algebraMap ℚ K (thetaOriginal b : ℚ)
  theta_graph : ∀ b, theta (gammaB b) = theta b
  theta_field : ∀ b, theta (etaB b) = theta b
  carter : Module.Basis J K (IntertwiningMap
    (originalRepresentation (weightedAverage B (fun b : B => (theta b : K))))
    (originalRepresentation (weightedAverage B (fun b : B => (theta b : K)))))
  representative : J → G
  scale : J → K
  fixed_representative : ∀ w, eta (representative w) = representative w
  operator : ∀ w, (carter w).toLinearMap = scale w •
    sandwichOperator (weightedAverage B (fun b : B => (theta b : K)))
      (MonoidAlgebra.single (representative w) (1 : K))
  phi : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap
    (originalRepresentation (weightedAverage B (fun b : B => (theta b : K))))
    (originalRepresentation (weightedAverage B (fun b : B => (theta b : K))))
  i : I
  p : K
  p_ne_zero : p ≠ 0
  p_ne_one : p ≠ 1
  tensor : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] MatrixProduct (K := K) n
  tensor_surjective : Function.Surjective tensor
  identityIndex : J
  identity_operator : (carter identityIndex).toLinearMap = 1
  leftIndex : Fin 5 → J
  left_distinct : ∀ j, leftIndex j ≠ identityIndex
  leftNorm : Fin 5 → Kˣ
  left_scale : ∀ j, scale (leftIndex j) = (leftNorm j : K)
  leftB1 : Fin 5 → B
  leftB2 : Fin 5 → B
  left_representative : ∀ j, gamma (representative (leftIndex j)) =
    (leftB1 j : G) * representative (leftIndex j.rev) * (leftB2 j : G)
  left_generator : ∀ j, ((actionMap
    (originalRepresentation (weightedAverage B (fun b : B => (theta b : K))))
    phi.toAlgHom).comp (left tensor)) (TypeA5FullTwistProductR43.simple q j) =
      (carter (leftIndex j)).toLinearMap
  rightIndex : J
  right_distinct : rightIndex ≠ identityIndex
  rightNorm : Kˣ
  right_scale : scale rightIndex = (rightNorm : K)
  rightB1 : B
  rightB2 : B
  right_representative : gamma (representative rightIndex) =
    (rightB1 : G) * representative rightIndex * (rightB2 : G)
  right_generator : ((actionMap
    (originalRepresentation (weightedAverage B (fun b : B => (theta b : K))))
    phi.toAlgHom).comp (right tensor))
      (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0) =
        (carter rightIndex).toLinearMap
  sigma : Matrix (n i) (n i) K →ₐ[K] Module.End K W
  sigma_injective : Function.Injective sigma
  basis : Module.Basis Tab K W
  labels : Tab → (Fin 6 ≃ Cells mu)
  seminormal : ∀ t k,
    (1 + (q - 1) • sigma (a5Map q p (componentMap n i q p tensor)
      (E6ConcreteFullTwistR43.additive q k))) (basis t) =
        q ^ cellContent mu (labels t k) • basis t
  j : n i

section OneLabel
variable (qNat : ℕ) (mu : PartitionOf 6) (hqNat : 1 < qNat)
  {G I J W Tab : Type*} [Group G] [Finite G] (B : Subgroup G) [Fintype B]
  (gamma eta : MulAut G) (gammaB etaB : MulAut B)
  (hGB : ∀ b : B, gamma (b : G) = (gammaB b : G))
  (hEB : ∀ b : B, eta (b : G) = (etaB b : G)) (thetaOriginal : B →* ℚˣ)
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [AddCommGroup W] [Module (coefficientField qNat mu) W]
  (D : RawSource (coefficientField qNat mu) mu (qNat : coefficientField qNat mu)
    (J := J) (W := W) (Tab := Tab) B gamma eta gammaB etaB thetaOriginal n)
  (f : ℕ) [NeZero f] (hgamma : gamma ^ 2 = 1) (heta : eta ^ f = 1)
  (hge : Commute gamma eta)

abbrev sourceRange := Range (coefficientField qNat mu) B D.theta n D.phi D.i D.j

local instance sourceRangeGroup : AddCommGroup (sourceRange qNat mu B gamma eta gammaB etaB thetaOriginal n D) :=
  E6OriginalConstituentCharacterR44.rangeAddCommGroup _ _ _ _ _ _ _

local instance sourceRangeModule : Module (coefficientField qNat mu)
    (sourceRange qNat mu B gamma eta gammaB etaB thetaOriginal n D) :=
  E6InvolutionOriginalFieldBoundR44.rangeModule qNat mu B D.theta n D.phi D.i D.j

local instance sourceRangeDimension : FiniteDimensional (coefficientField qNat mu)
    (sourceRange qNat mu B gamma eta gammaB etaB thetaOriginal n D) :=
  E6OriginalConstituentCharacterR44.rangeFiniteDimensional _ _ _ _ _ _ _

abbrev sourceNormal : Representation (coefficientField qNat mu) G
    (sourceRange qNat mu B gamma eta gammaB etaB thetaOriginal n D) :=
  originalRange (coefficientField qNat mu) B D.theta n D.phi D.i D.j

/-- This is the derived actual K-model, never a source-data field. -/
def sourceModel : Representation (coefficientField qNat mu) (Ambient gamma eta f hgamma heta hge)
    (sourceRange qNat mu B gamma eta gammaB etaB thetaOriginal n D) :=
  literalExtension (coefficientField qNat mu) B gamma eta gammaB etaB hGB hEB
    D.theta D.theta_graph D.theta_field D.carter D.representative D.scale
    D.fixed_representative D.operator n D.phi D.i mu (qNat : coefficientField qNat mu)
    D.p (by exact_mod_cast (show qNat ≠ 0 by omega))
    (by exact_mod_cast (show qNat ≠ 1 by omega)) D.p_ne_zero D.p_ne_one D.tensor D.tensor_surjective
    D.identityIndex D.identity_operator D.leftIndex D.left_distinct D.leftNorm D.left_scale
    D.leftB1 D.leftB2 D.left_representative D.left_generator
    D.rightIndex D.right_distinct D.rightNorm D.right_scale D.rightB1 D.rightB2
    D.right_representative D.right_generator D.sigma D.sigma_injective D.basis D.labels D.seminormal
    (chosenScalar qNat (by omega) mu) (chosenScalar_ne_zero qNat (by omega) mu)
    (chosenScalar_square qNat (by omega) mu) f hgamma heta hge D.j

local instance ambientFinite : Finite (Ambient gamma eta f hgamma heta hge) :=
  E6OriginalConstituentCharacterR44.ambientFinite gamma eta f hgamma heta hge

/-- The precise source dictionary is on the original normal-group range. -/
theorem source_affords (chi : OrdinaryIrreducibleCharacter G)
    (hchi : chi.character = (IntegralReduction.baseChange (O := coefficientField qNat mu) (k := ℂ)
      (sourceNormal qNat mu B gamma eta gammaB etaB thetaOriginal n D)).character) :
    ∃ Xi : OrdinaryIrreducibleCharacter (Ambient gamma eta f hgamma heta hge),
      (∀ g, Xi.character (SemidirectProduct.inl g) = chi.character g) ∧
      Xi.field ≤ coefficientField qNat mu ∧
      Xi.character = (IntegralReduction.baseChange (O := coefficientField qNat mu) (k := ℂ)
        (sourceModel qNat mu hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal n D
          f hgamma heta hge)).character :=
  E6InvolutionOriginalFieldBoundR44.same_original_afforded_extension qNat mu hqNat
    B gamma eta gammaB etaB hGB hEB D.theta D.theta_graph D.theta_field
    D.carter D.representative D.scale D.fixed_representative D.operator n D.phi D.i D.p
    D.p_ne_zero D.p_ne_one D.tensor D.tensor_surjective D.identityIndex D.identity_operator
    D.leftIndex D.left_distinct D.leftNorm D.left_scale D.leftB1 D.leftB2 D.left_representative
    D.left_generator D.rightIndex D.right_distinct D.rightNorm D.right_scale D.rightB1 D.rightB2
    D.right_representative D.right_generator D.sigma D.sigma_injective D.basis D.labels D.seminormal
    f hgamma heta hge D.j chi hchi
end OneLabel

attribute [local instance] sourceRangeGroup sourceRangeModule sourceRangeDimension ambientFinite

section AllLabels
variable (qNat : ℕ) (hqNat : 1 < qNat) {G : Type*} [Group G] [Finite G]
  (B : Subgroup G) [Fintype B] (gamma eta : MulAut G) (gammaB etaB : MulAut B)
  (hGB : ∀ b : B, gamma (b : G) = (gammaB b : G))
  (hEB : ∀ b : B, eta (b : G) = (etaB b : G)) (thetaOriginal : B →* ℚˣ)
  (I J W Tab : Label → Type*) [∀ l, Fintype (I l)] [∀ l, DecidableEq (I l)]
  (n : ∀ l, I l → Type*) [∀ l i, Fintype (n l i)] [∀ l i, DecidableEq (n l i)]
  [∀ l, AddCommGroup (W l)] [∀ l, Module (coefficientField qNat l.1) (W l)]
  (D : ∀ l : Label, RawSource (coefficientField qNat l.1) l.1 (qNat : coefficientField qNat l.1)
    (J := J l) (W := W l) (Tab := Tab l) B gamma eta gammaB etaB thetaOriginal (n l))
  (f : ℕ) [NeZero f] (hgamma : gamma ^ 2 = 1) (heta : eta ^ f = 1)
  (hge : Commute gamma eta)
  (series : Finset (OrdinaryIrreducibleCharacter G))
  (constituent : Label → OrdinaryIrreducibleCharacter G)
  (hin : ∀ l, constituent l ∈ series) (hdistinct : Function.Injective constituent)
  (hseries : series.card = 22)
  (hchi : ∀ l, (constituent l).character =
    (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
      (sourceNormal qNat l.1 B gamma eta gammaB etaB thetaOriginal (n l) (D l))).character)

include hchi in
/-- Every character in the ORIGINAL series has the derived selected-field
model. The original label is obtained from the actual induced constituents. -/
theorem all_original_afforded (chi : {chi // chi ∈ series}) :
    let l := originalLabel series constituent hin hdistinct hseries chi
    ∃ Xi : OrdinaryIrreducibleCharacter (Ambient gamma eta f hgamma heta hge),
      (∀ g, Xi.character (SemidirectProduct.inl g) = chi.val.character g) ∧
      Xi.field ≤ coefficientField qNat l.1 ∧
      Xi.character = (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
        (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal (n l) (D l)
          f hgamma heta hge)).character := by
  let l := originalLabel series constituent hin hdistinct hseries chi
  obtain ⟨Xi, hres, hfield, hmodel⟩ := source_affords qNat l.1 hqNat B gamma eta gammaB etaB
    hGB hEB thetaOriginal (n l) (D l) f hgamma heta hge (constituent l) (hchi l)
  refine ⟨Xi, ?_, hfield, hmodel⟩
  intro g
  exact (hres g).trans (congrArg (fun x : OrdinaryIrreducibleCharacter G => x.character g)
    (original_label_affords series constituent hin hdistinct hseries chi))

include hchi in
/-- Split Step 2: all22 original characters, with exactly20 even and2 odd
Hecke-label classes and an actual selected-field model for each character.
No statement that the two coefficient fields are distinct is made. -/
theorem original_step2 :
    Fintype.card {chi : {chi // chi ∈ series} //
      E6InvolutionPartitionExponentsR43.partitionExponent
        (originalLabel series constituent hin hdistinct hseries chi).1 % 2 = 0} = 20 ∧
    Fintype.card {chi : {chi // chi ∈ series} //
      E6InvolutionPartitionExponentsR43.partitionExponent
        (originalLabel series constituent hin hdistinct hseries chi).1 % 2 = 1} = 2 ∧
    (∀ chi : {chi // chi ∈ series},
      E6InvolutionPartitionExponentsR43.partitionExponent
        (originalLabel series constituent hin hdistinct hseries chi).1 % 2 = 0 →
      coefficientField qNat (originalLabel series constituent hin hdistinct hseries chi).1 = ⊥) ∧
    (∀ chi : {chi // chi ∈ series},
      E6InvolutionPartitionExponentsR43.partitionExponent
        (originalLabel series constituent hin hdistinct hseries chi).1 % 2 = 1 →
      coefficientField qNat (originalLabel series constituent hin hdistinct hseries chi).1 =
        E6FullTwistNormalizationR43.quadraticField qNat) ∧
    ∀ chi : {chi // chi ∈ series},
      let l := originalLabel series constituent hin hdistinct hseries chi
      ∃ Xi : OrdinaryIrreducibleCharacter (Ambient gamma eta f hgamma heta hge),
        (∀ g, Xi.character (SemidirectProduct.inl g) = chi.val.character g) ∧
        Xi.field ≤ coefficientField qNat l.1 ∧
        Xi.character = (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
          (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal (n l) (D l)
            f hgamma heta hge)).character :=
  ⟨even_original_card series constituent hin hdistinct hseries,
   odd_original_card series constituent hin hdistinct hseries,
   fun chi h => field_of_even qNat _ h,
   fun chi h => field_of_odd qNat _ h,
   all_original_afforded qNat hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal I J W Tab n D
     f hgamma heta hge series constituent hin hdistinct hseries hchi⟩
end AllLabels
end Feit.E6AllOriginalInvolutionFieldsR44
