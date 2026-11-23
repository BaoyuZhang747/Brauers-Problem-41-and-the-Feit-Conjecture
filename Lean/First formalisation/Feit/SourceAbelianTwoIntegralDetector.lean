import Feit.LiteralOrdinaryAbelianDetector
import Feit.SourceAbelianTwoCharacterCoordinates
import Feit.SourceAbelianTwoRealExtension
import Feit.IntegralFunctionBasisCoordinates

/-! Fixed-modular-system source coordinates for `abelian_two_detector.tex`.
The group is literally N semidirect (O times P), rho and its basic set live on
the original N, and alpha lives on the literal N semidirect O. Their actual
subgroup characters, actions, fields and integer function bases are transported
explicitly. The odd real extension supplies rationality of alpha, all group
geometry and the stable lattice are constructed, and the original prescribed X
is retained. A global block-union/Brauer-convention identification is separate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceAbelianTwoIntegralDetector

open NumberField NumberFieldModularSystem OrdinaryCharacterAction
open ResidueBrauerCharacter IntegralFunctionBasis AbelianTwoSemidirectGeometry

variable {N O P : Type} [Group N] [Group O] [Group P]
  [Finite N] [Finite O] [Finite P] [IsCyclic O] [IsMulCommutative P]
  (φ : O × P →* MulAut N)
  (ρ : Irr N) (α : Irr (N ⋊[oddAction φ] O))
  (X : CharacterExtensions (middleL φ) (middleCharacter φ α))
  (ℬ : Set (Irr N))
  (D : CommonDetectorCoefficientField X.val (selectedCharacter (B := normalBasicSet φ ℬ)))
  (ℓ : ℕ) [Fact ℓ.Prime]
  (𝔭 : Ideal (𝓞 D.normalFamily.field)) [𝔭.IsMaximal]
  [𝔭.LiesOver (Ideal.span {(ℓ : ℤ)})]
  (E : Type) [Field E] [IsAlgClosed E]
  [Algebra (residueField D.normalFamily.field 𝔭) E]
  [Algebra (localRing D.normalFamily.field 𝔭) E]
  [IsScalarTower (localRing D.normalFamily.field 𝔭)
    (residueField D.normalFamily.field 𝔭) E]

/-- Actual source semidirect data and ordinary functions give unramifiedness
of the same X. The source basis is evaluated on original-N prime-regular
elements; the right side is the explicit pullback of the fixed-system Brauer
functions. There are no quotient-cardinality, action, middle-rationality,
extension-of-a-modular-class, inertia or unramifiedness premises. -/
theorem characterField_unramified
    (hO : Odd (Nat.card O)) (hP : IsPGroup 2 P)
    (hA : BrauerRealisationInput (Ambient φ))
    (hL : BrauerRealisationInput (middleL φ))
    (hrational : ρ.field = ⊥)
    (hαreal : ∀ a : N ⋊[oddAction φ] O, star (α a) = α a)
    (hαρ : ∀ n : N, α (SemidirectProduct.inl n) = ρ n)
    (hℓtwo : ℓ ≠ 2)
    (hℬ : IsStable (twoAction φ) ℬ) (hρ : ρ ∈ ℬ)
    (hinv : ∀ e : O × P, ∀ n : N, ρ (φ e n) = ρ n)
    (hLI : LatticeIndependenceInput
      (systemOfLiesOver D.normalFamily.field 𝔭 (Fact.out : ℓ.Prime)))
    (r : CompatibleResidueRootLift (localRing D.normalFamily.field 𝔭) E
      (primeRegularExponent ℓ (normalN φ))) :
    letI : CharP (residueField D.normalFamily.field 𝔭) ℓ :=
      characteristic_of_liesOver D.normalFamily.field 𝔭 (Fact.out : ℓ.Prime)
    letI : CharP E ℓ := charP_of_injective_algebraMap
      (algebraMap (residueField D.normalFamily.field 𝔭) E).injective ℓ
    ∀ (_htrace : StableReductionBrauerTraceInput (Fact.out : ℓ.Prime)
      (systemOfLiesOver D.normalFamily.field 𝔭 (Fact.out : ℓ.Prime)) r)
      (S : Set (IrreducibleBrauerFunction (K := ℂ) (Fact.out : ℓ.Prime) r))
      (_hS : ∀ p : P, ∀ ψ ∈ S,
        (MulAut.conjNormal (twoInclusion φ p) : MulAut (normalN φ)) • ψ ∈ S)
      (_hbase : IsBasisOfLattice
        (fun i : Selected ℬ => fun n : PrimeRegularElement (G := N) ℓ =>
          selectedCharacter i n.val)
        (fun ψ : S => fun n : PrimeRegularElement (G := N) ℓ =>
          ψ.val.val (primeRegularGroupEquiv ℓ (normalEquiv φ) n))),
      (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  let : CharP (residueField D.normalFamily.field 𝔭) ℓ :=
    characteristic_of_liesOver D.normalFamily.field 𝔭 (Fact.out : ℓ.Prime)
  let : CharP E ℓ := charP_of_injective_algebraMap
    (algebraMap (residueField D.normalFamily.field 𝔭) E).injective ℓ
  intro htrace S hS hbase
  have hmiddle : (middleCharacter φ α).field = ⊥ :=
    middle_rational_of_real φ ρ (middleCharacter φ α) hO hL hrational
      (fun a => by simpa only [middleCharacter_apply] using hαreal ((middleEquiv φ).symm a))
      (middleCharacter_normalValues φ ρ α hαρ)
  have hS' : ∀ g : twoComplement φ, ∀ ψ ∈ S,
      (MulAut.conjNormal (g : Ambient φ) : MulAut (normalN φ)) • ψ ∈ S := by
    intro g ψ hψ
    obtain ⟨p, hp⟩ := g.property
    rw [← hp]
    exact hS p ψ hψ
  have hbase' : IsBasisOfLattice
      (fun i : Selected (normalBasicSet φ ℬ) =>
        fun n : PrimeRegularElement (G := normalN φ) ℓ => selectedCharacter i n.val)
      (fun ψ : S => ψ.val.val) := by
    apply IntegralFunctionBasis.of_coordinates (selectedNormalEquiv φ ℬ)
      (primeRegularGroupEquiv ℓ (normalEquiv φ))
    have hreg (n : PrimeRegularElement (G := N) ℓ) :
        (normalEquiv φ).symm (primeRegularGroupEquiv ℓ (normalEquiv φ) n).val = n.val :=
      (normalEquiv φ).symm_apply_apply n.val
    simpa only [selectedNormalEquiv_character, bottomCharacter_apply,
      hreg] using hbase
  exact LiteralOrdinaryAbelianDetector.characterField_unramified_of_source_functions
    (normalN φ) (middleL φ) (normalN_le_middleL φ) (middleCharacter φ α) X
    (twoComplement φ) (normalBasicSet φ ℬ) D ℓ 𝔭 E
    (quotient_isPGroup φ hP) (twoComplement_isPGroup φ hP) hA hmiddle hℓtwo
    (ComplementQuotientLines.quotient_on_complement_surjective
      (middleL φ) (twoComplement φ) (middleL_complement φ))
    (normalBasicSet_stable φ ℬ hℬ) (bottomCharacter φ ρ)
    (bottomCharacter_mem_normalBasicSet φ ℬ ρ hρ)
    (bottomCharacter_invariant φ ρ hinv)
    (middleCharacter_normalValues φ ρ α hαρ) hLI
    (stableIntegralLattice (localRing D.normalFamily.field 𝔭) D.ambientRepresentation)
    r htrace S hS' hbase'

end Feit.SourceAbelianTwoIntegralDetector
