import Feit.E6PrincipalRepresentativeJointR44
import Feit.OrdinaryCoordinates
import Feit.FiniteCyclotomicRealisation

/-! E6 Step 2: the constructed ORIGINAL-space extension affords an actual
ordinary irreducible character extending the SAME original constituent, with
character-field containment in its coefficient field. The normal-group
character identification is on the SAME selected standard matrix range; it
is precise scalar-extension/constituent source data, not an extension input.
No extra base-change foundation or minimal-field claim is introduced. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Feit.E6OriginalConstituentCharacterR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open HeckeBlockCorrectionR14 E6SplitGraphFieldRangeR43
open StandardMatrixProductCornerR2 MatrixComponentRangeR14 E6SameBlockOperatorsR44
open PartitionJordanStringsR3 E6JucysMurphyScalarR43 E6PartitionNormalizationR43
open E6A5ComponentGenerationR44 E6OriginalBlockDictionaryR44

/-- Trace commutes with scalar extension; keep the concrete operator opaque. -/
private theorem baseChange_character {F H V : Type*} [Field F] [Algebra F ℂ]
    [Monoid H] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (rho : Representation F H V) (g : H) :
    (IntegralReduction.baseChange (O := F) (k := ℂ) rho).character g =
      algebraMap F ℂ (rho.character g) :=
  LinearMap.trace_baseChange (rho g) ℂ

/-- Combine coordinate-character and scalar-extension trace identities before
specializing to the large original E6 operator telescope. -/
private theorem ofBaseChange_character {F H V : Type*} [Field F] [Algebra F ℂ]
    [Group H] [Finite H] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (rho : Representation F H V)
    (hir : Representation.IsIrreducible (IntegralReduction.baseChange (O := F) (k := ℂ) rho))
    (g : H) :
    (OrdinaryIrreducibleCharacter.ofRepresentation
      (IntegralReduction.baseChange (O := F) (k := ℂ) rho) hir).character g =
      algebraMap F ℂ (rho.character g) :=
  (congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character _ hir) g).trans
    (baseChange_character rho g)

private theorem baseChange_character_eq {F H L V : Type*} [Field F] [Algebra F ℂ]
    [Monoid H] [Monoid L] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (rho : Representation F H V) (tau : Representation F L V) (g : H) (h : L)
    (heq : rho g = tau h) :
    (IntegralReduction.baseChange (O := F) (k := ℂ) rho).character g =
      (IntegralReduction.baseChange (O := F) (k := ℂ) tau).character h := by
  rw [baseChange_character, baseChange_character]
  exact congrArg (fun t : Module.End F V => algebraMap F ℂ (LinearMap.trace F V t)) heq

variable (K : IntermediateField ℚ ℂ) {G I J W Tab : Type*} [Group G] [Finite G]
  (B : Subgroup G) [Fintype B]
  (gamma eta : MulAut G) (gammaB etaB : MulAut B)
  (hGB : ∀ b : B, gamma (b : G) = (gammaB b : G))
  (hEB : ∀ b : B, eta (b : G) = (etaB b : G))
  (theta : B →* Kˣ) (hThetaG : ∀ b, theta (gammaB b) = theta b)
  (hThetaE : ∀ b, theta (etaB b) = theta b)


variable (carter : Module.Basis J K (IntertwiningMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K)))))))
  (representative : J → G) (scale : J → K)
  (hfixed : ∀ w, eta (representative w) = representative w)
  (hoperator : ∀ w, (carter w).toLinearMap = scale w •
    sandwichOperator (weightedAverage B ((fun b : B => (theta b : K)))) (MonoidAlgebra.single (representative w) (1 : K)))
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [AddCommGroup W] [Module K W]
  (phi : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K)))))) (i : I)
  (mu : PartitionOf 6) (q p : K) (hq : q ≠ 0) (hq1 : q ≠ 1) (hp : p ≠ 0) (hp1 : p ≠ 1)
  (E : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] MatrixProduct (K := K) n)
  (hE : Function.Surjective E)


variable
  (identityIndex : J) (hidentity : (carter identityIndex).toLinearMap = 1)
  (leftIndex : Fin 5 → J) (hneL : ∀ j, leftIndex j ≠ identityIndex)
  (normL : Fin 5 → Kˣ) (hscaleL : ∀ j, scale (leftIndex j) = (normL j : K))
  (bL1 bL2 : Fin 5 → B)
  (hrepL : ∀ j, gamma (representative (leftIndex j)) =
    (bL1 j : G) * representative (leftIndex j.rev) * (bL2 j : G))
  (hgeneratorL : ∀ j, ((actionMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) phi.toAlgHom).comp (left E)) (TypeA5FullTwistProductR43.simple q j) =
    (carter (leftIndex j)).toLinearMap)
  (rightIndex : J) (hneR : rightIndex ≠ identityIndex)
  (normR : Kˣ) (hscaleR : scale rightIndex = (normR : K)) (bR1 bR2 : B)
  (hrepR : gamma (representative rightIndex) =
    (bR1 : G) * representative rightIndex * (bR2 : G))
  (hgeneratorR : ((actionMap (originalRepresentation (weightedAverage B ((fun b : B => (theta b : K))))) phi.toAlgHom).comp (right E)) (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = (carter rightIndex).toLinearMap)
  (sigma : Matrix (n i) (n i) K →ₐ[K] Module.End K W) (hsigma : Function.Injective sigma)
  (b : Module.Basis Tab K W) (labels : Tab → (Fin 6 ≃ Cells mu))
  (hseminormal : ∀ t k,
    (1 + (q - 1) • sigma (a5Map q p (componentMap n i q p E)
      (E6ConcreteFullTwistR43.additive q k))) (b t) =
        q ^ cellContent mu (labels t k) • b t)
  (c : K) (hc : c ≠ 0) (hcq : c ^ 2 = q ^ naturalExponent mu)
  (f : ℕ) [NeZero f] (hgamma : gamma ^ 2 = 1) (heta : eta ^ f = 1)
  (hge : Commute gamma eta)

abbrev Range (j : n i) := LinearMap.range (blockAction n (originalRepresentation (weightedAverage B (fun b : B => (theta b : K)))) phi i (diagonalUnit j)).toLinearMap

local instance rangeAddCommGroup (j : n i) : AddCommGroup (Range K B theta n phi i j) :=
  E6PrincipalRepresentativeJointR44.standardRangeAddCommGroup
    (B := B) (theta := theta) (n := n) (phi := phi) (i := i) (j := j)

/-- Finite dimensionality comes from the literal inclusion into K[G]. -/
local instance rangeFiniteDimensional (j : n i) : FiniteDimensional K (Range K B theta n phi i j) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let emb : Range K B theta n phi i j →ₗ[K] MonoidAlgebra K G :=
    { toFun := fun x => x.val.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective emb (by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact Subtype.ext h)

abbrev originalRange (j : n i) : Representation K G (Range K B theta n phi i j) :=
  (blockAction n (originalRepresentation (weightedAverage B (fun b : B => (theta b : K)))) phi i (diagonalUnit j)).range.toRepresentation

/-- Exact existing joint action, with no independently chosen extension. -/
def literalExtension (j : n i) :
    Representation K (Ambient gamma eta f hgamma heta hge) (Range K B theta n phi i j) :=
  E6PrincipalRepresentativeJointR44.extension B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge (diagonalUnit j)

def complexExtension (j : n i) :
    Representation ℂ (Ambient gamma eta f hgamma heta hge) (ℂ ⊗[K] (Range K B theta n phi i j)) :=
  IntegralReduction.baseChange (O := K) (k := ℂ)
    (G := Ambient gamma eta f hgamma heta hge) (M := Range K B theta n phi i j)
    (literalExtension K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j)

theorem complexExtension_irreducible (j : n i) :
    Representation.IsIrreducible (complexExtension K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j) := by
  exact E6PrincipalRepresentativeJointR44.standard_extension_absolutely_irreducible
    B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j ℂ

local instance ambientFinite : Finite (Ambient gamma eta f hgamma heta hge) :=
  Finite.of_equiv (G × Actors f)
    (SemidirectProduct.equivProd (φ := productHom 2 f gamma eta hgamma heta hge)).symm

/-- The actual ordinary character of the constructed extension. -/
def character (j : n i) : OrdinaryIrreducibleCharacter (Ambient gamma eta f hgamma heta hge) :=
  OrdinaryIrreducibleCharacter.ofRepresentation (complexExtension K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j)
    (complexExtension_irreducible K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j)

set_option diagnostics true in
theorem character_value (j : n i) (a : Ambient gamma eta f hgamma heta hge) :
    (character K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j).character a =
      algebraMap K ℂ ((literalExtension K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j).character a) := by
  exact ofBaseChange_character (F := K) (H := Ambient gamma eta f hgamma heta hge)
    (V := Range K B theta n phi i j)
    (literalExtension K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j)
    (complexExtension_irreducible K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j) a

theorem character_field_le (j : n i) :
    (character K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j).field ≤ K := by
  apply characterField_le_iff.mpr
  intro a
  rw [character_value]
  exact ((literalExtension K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j).character a).property

/-- The source identity concerns the original normal-group range only. -/
theorem character_restricts (j : n i) (chi : OrdinaryIrreducibleCharacter G)
    (hchi : chi.character = (IntegralReduction.baseChange (O := K) (k := ℂ)
      (G := G) (M := Range K B theta n phi i j) (originalRange K B theta n phi i j)).character)
    (g : G) :
    (character K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j).character (SemidirectProduct.inl g) = chi.character g := by
  rw [character, OrdinaryIrreducibleCharacter.ofRepresentation_character]
  unfold complexExtension
  have hr := E6PrincipalRepresentativeJointR44.extension_inl
    B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge (diagonalUnit j) g
  change literalExtension K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j (SemidirectProduct.inl g) =
    originalRange K B theta n phi i j g at hr
  exact (baseChange_character_eq
    (literalExtension K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j) (originalRange K B theta n phi i j)
    (SemidirectProduct.inl g) g hr).trans (congrFun hchi g).symm

include gammaB etaB hGB hEB hThetaG hThetaE carter representative scale hfixed hoperator
  mu q p hq hq1 hp hp1 E hE identityIndex hidentity leftIndex hneL normL hscaleL
  bL1 bL2 hrepL hgeneratorL rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
  sigma hsigma b labels hseminormal c hc hcq in
/-- The same original constituent is afforded by the scalar extension of the
literal K-model; the field containment is a further consequence. -/
theorem same_original_extension (j : n i) (chi : OrdinaryIrreducibleCharacter G)
    (hchi : chi.character = (IntegralReduction.baseChange (O := K) (k := ℂ)
      (G := G) (M := Range K B theta n phi i j) (originalRange K B theta n phi i j)).character) :
    ∃ Xi : OrdinaryIrreducibleCharacter (Ambient gamma eta f hgamma heta hge),
      (∀ g : G, Xi.character (SemidirectProduct.inl g) = chi.character g) ∧ Xi.field ≤ K ∧
        Xi.character = (complexExtension K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j).character :=
  ⟨character K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j,
    character_restricts K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j chi hchi,
    character_field_le K B gamma eta gammaB etaB hGB hEB theta hThetaG hThetaE
      carter representative scale hfixed hoperator n phi i mu q p hq hq1 hp hp1 E hE
      identityIndex hidentity leftIndex hneL normL hscaleL bL1 bL2 hrepL hgeneratorL
      rightIndex hneR normR hscaleR bR1 bR2 hrepR hgeneratorR
      sigma hsigma b labels hseminormal c hc hcq f hgamma heta hge j,
     OrdinaryIrreducibleCharacter.ofRepresentation_character _ _⟩

end Feit.E6OriginalConstituentCharacterR44
