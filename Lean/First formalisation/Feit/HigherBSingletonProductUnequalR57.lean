import Feit.HigherBSingletonFieldUnequalR57
import Feit.HigherBSingletonProductJordanR57

/-! Original unequal involution application on the SAME paired-form dual
model, using the actual two factor character families and their constructed
product Jordan source. This removes the arbitrary centralizer-character map,
its injectivity/rationality and field-fixation premises. The actual product
label dictionaries, ordinary covariance, SV, series, Spin, trace and original
algebraic interpretation remain explicit. The prescribed rho/theta/label and
entire cover conclusion are unchanged. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonProductUnequalR57
open Matrix NumberField CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open HigherBSingletonShortRootR54 HigherBSingletonCoreLineR54
open HigherBSingletonPrimeTorusLineR54 HigherBSingletonNormalizedLowerR54
open HigherBSingletonAmbientNormLiftR54 HigherBSingletonOriginalLowerR55
open HigherBSingletonSplitOrthogonalR55 HigherBSingletonOrthogonalFieldModelR55
open HigherBSingletonOriginalOmegaR55 CyclicComplexPairingR3 CyclicNormCarrier
open scoped MatrixGroups

variable (p : ℕ) [Fact p.Prime]
  (k : Type) [Field k] [Finite k] [CharP k p]
  [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] (n : ℕ)

local notation "A0" => Model k n (ZMod p)
local notation "S0" => omega k n (ZMod p)
local notation "D0" => normal k n (ZMod p)
local notation "i0" => iota k n (ZMod p)
local notation "phi0" => phi k n (ZMod p)

local instance omegaNormal : (S0).Normal := omega_normal k n (ZMod p)

/-- The actual factor families supply the SAME parameter Jordan source;
the original prescribed-character cover conclusion is unchanged. -/
theorem exists_product_coordinate_cover
    (L : Type) [Field L] [Algebra (ZMod p) L]
    [Algebra.IsAlgebraic (ZMod p) L] [IsAlgClosed L]
    [Algebra k L] [Algebra.IsAlgebraic k L]
    (m : ℕ) (hcard : Nat.card k = Nat.card (ZMod p) ^ (2 * m))
    (hodd : p ≠ 2)
    (spin : orthogonal k n →* OddOrthogonalSpinorTorusR34.SquareClasses k)
    (hTaylor : TaylorKernelStatement k n spin)
    (hreflection : ∀ a, spin (HigherBSingletonThirdPlaneR55.reflection k n a) =
      QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a)
    (hSL3 : Group.IsPerfect (SL(3,k)))
    (canonical : A0 ≃* MulAut (omegaSO k n))
    (hinner : ∀ (d : specialOrthogonal k n) (z : omegaSO k n),
      (canonical (SemidirectProduct.inl d) z : specialOrthogonal k n) = d * z * d⁻¹)
    (hcanonicalField : ∀ z : omegaSO k n,
      (canonical phi0 z : specialOrthogonal k n) =
        fieldAutomorphism k n (ZMod p) z)
    (d : (field (ZMod p) L 2)ˣ) (hd8 : orderOf d = 8)
    (a r : ℕ) (hsr : 2 * m = 2 ^ a * r)
    (hr : Odd r) (rho : Irr S0) (theta : Irr D0)
    (hLiesAbove : Irr.LiesAbove (Subgroup.inclusion (omega_le_normal k n (ZMod p))) rho theta)
    {K : Type} [Field K] [Finite K] (u v : ℕ) (huv : u < v) (hK2 : (2 : K) ≠ 0)
    {I J : Type}
    (sigma : K ≃+* K)
    (character : (I × J) → Irr D0)
    (left : I → Irr (HigherBSingletonSymplecticFactorsR57.factorGroup K u v false))
    (right : J → Irr (HigherBSingletonSymplecticFactorsR57.factorGroup K u v true))
    (hleft : Function.Injective left) (hright : Function.Injective right)
    (hleftRat : ∀ i x, ∃ c : ℚ, left i x = (c : ℂ))
    (hrightRat : ∀ i x, ∃ c : ℚ, right i x = (c : ℂ))
    (hleftField : ∀ i x, left i (HigherBSingletonSymplecticCharactersR57.factorField K u v sigma false x) = left i x)
    (hrightField : ∀ i x, right i (HigherBSingletonSymplecticCharactersR57.factorField K u v sigma true x) = right i x)
    (conjugationLabel : HigherBSingletonDualSymplecticR56.symplectic K u v → Equiv.Perm (I × J))
    (coefficientLabel : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm (I × J))
    (conjugation_character : ∀ (w : Subgroup.centralizer
      ({HigherBSingletonDualSymplecticR56.originalParameter K u v} : Set (HigherBSingletonDualSymplecticR56.symplectic K u v))) i x,
    (HigherBSingletonProductJordanR57.productFamily K u v hK2 left right) (conjugationLabel w.val i) x = (HigherBSingletonProductJordanR57.productFamily K u v hK2 left right) i (w*x*w⁻¹))
    (coefficient_character : ∀ tau i x,
    (HigherBSingletonProductJordanR57.productFamily K u v hK2 left right) (coefficientLabel tau i) x = tau ((HigherBSingletonProductJordanR57.productFamily K u v hK2 left right) i x))
    (fieldLabel : Equiv.Perm (I × J))
    (field_character : ∀ i x,
    (HigherBSingletonProductJordanR57.productFamily K u v hK2 left right) (fieldLabel i) x = (HigherBSingletonProductJordanR57.productFamily K u v hK2 left right) i (HigherBSingletonSymplecticFieldR57.centralizerField K u v sigma x))
    (ordinary_covariance : ∀ i g, character i g = character (fieldLabel i) ((MulAut.conjNormal phi0).symm g))
    (sv_criterion : ∀ i,
    (∀ tau : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℕ,
      Nat.Coprime r (Monoid.exponent D0) ∧
      G2IsolatedJordanAdapterR30.RootPower (Monoid.exponent D0) tau r ∧
      (∃ w : HigherBSingletonDualSymplecticR56.symplectic K u v,
        w * HigherBSingletonDualSymplecticR56.originalParameter K u v * w⁻¹ = (HigherBSingletonDualSymplecticR56.originalParameter K u v)^r) ∧
      ∀ w : HigherBSingletonDualSymplecticR56.symplectic K u v,
        w * HigherBSingletonDualSymplecticR56.originalParameter K u v * w⁻¹ = (HigherBSingletonDualSymplecticR56.originalParameter K u v)^r →
          conjugationLabel w i = coefficientLabel tau i) →
      (character i).field ≤ ⊥)
    (label : (I × J)) (hJordan : character label = theta)
    (dualSeries : HigherBSingletonDualSymplecticR56.symplectic K u v → Set (Irr D0))
    (hdualPartition : ∀ t w, ¬ IsConj t w → Disjoint (dualSeries t) (dualSeries w))
    (htwist : ∀ chi ∈ dualSeries (HigherBSingletonDualSymplecticR56.originalParameter K u v),
      chi.twist (HigherBSingletonQuotientLineR56.inflatedLine k n (ZMod p)
        spin hreflection hSL3 (CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two hodd)
        hTaylor) ∈ dualSeries (HigherBSingletonDualSymplecticR56.centralNegative K u v *
        HigherBSingletonDualSymplecticR56.originalParameter K u v))
    (htheta : theta ∈ dualSeries (HigherBSingletonDualSymplecticR56.originalParameter K u v))
    {T : Type} (series : T → Set (Irr D0))
    (hpartition : ∀ i j (chi : Irr D0), chi ∈ series i → chi ∈ series j → i = j)
    (perm : A0 → T → T)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (s : T) (hocc : theta ∈ series s)
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (hA : BrauerRealisationInput A0) (hD : BrauerRealisationInput D0)
    (hMiddle : BrauerRealisationInput (overgroup D0 phi0 (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput D0)
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis D0 (residue ell hell) Fbasis (series s))
    {U : Type} [Group U] [Finite U]
    (C : UniversalPerfectCentralCover U S0)
    (chi : OrdinaryIrreducibleCharacter U)
    (htrace : ∀ u, chi.character u = rho.realization.character (C.projection u)) :
    ∃ X : CharacterExtensions S0 rho, ∃ j : Fin (2 ^ a), ∃ x : kˣ,
      let h := ambientTorus (ZMod p) L k m hcard i0 (x, 1) * phi0
      let f := coefficient (ZMod p) L k m hcard
      let b := basis (ZMod p) L 2 (by decide)
      ∃ Y : carrier (base f b i0 d) h →* ℂˣ,
      ∃ P : CyclotomicMatchedPairData S0 (carrier (base f b i0 d) h)
        rho.realization (conjugationImage S0),
      ∃ Q : CyclotomicMatchedPairRealization U chi chi.automorphismStabilizer,
        (∀ z : D0, X (z : A0) = theta z) ∧
        X.val.field ≤ cyclotomicField (8 * 2 ^ a * p) ∧
        h * phi0⁻¹ ∈ S0 ∧
        S0 ⊓ carrier (base f b i0 d) h = (lowerMap f b i0 d).range ∧
        Y (generator (base f b i0 d) h) = complexRoot (8 * 2 ^ a) ^ (j : ℕ) ∧
        P.alpha.field = cyclotomicField (8 * p) ∧
        P.upperDimension = X.val.realization.degree ∧
        HEq P.upper (hA.realise X.val.realization).representation ∧
        P.lowerDimension = 1 ∧
        HEq P.lower (CyclotomicLinearCharacter.representation Y) ∧
        conjugationImage S0 = rho.realization.automorphismStabilizer ∧
        Q.pair.alpha.field = cyclotomicField (8 * p) ∧
        HEq Q.pair.upper
          (P.upper.comp (UniversalSemidirectPullback.projection S0 C)) ∧
        HEq Q.pair.lower
          (P.lower.comp (MatchedSurjectivePullback.lowerMap
            (UniversalSemidirectPullback.projection S0 C)
            (carrier (base f b i0 d) h))) := by
  let jordan := HigherBSingletonProductJordanR57.toSource K u v hK2 sigma
    (MulAut.conjNormal phi0) left right hleft hright hleftRat hrightRat
    hleftField hrightField character conjugationLabel coefficientLabel
    conjugation_character coefficient_character fieldLabel field_character
    ordinary_covariance sv_criterion
  exact HigherBSingletonSymplecticUnequalR57.exists_unequal_coordinate_cover p k n
    L m hcard hodd spin hTaylor hreflection hSL3 canonical hinner hcanonicalField
    d hd8 a r hsr hr rho theta hLiesAbove u v huv hK2
    jordan label hJordan dualSeries hdualPartition htwist htheta
    series hpartition perm hperm s hocc Fbasis hA hD hMiddle residue hpublished hCE
    C chi htrace

end Feit.HigherBSingletonProductUnequalR57
