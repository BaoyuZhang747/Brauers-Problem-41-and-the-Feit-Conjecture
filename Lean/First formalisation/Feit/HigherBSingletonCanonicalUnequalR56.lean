import Feit.HigherBSingletonUnequalPrescribedR56
import Feit.HigherBSingletonQuotientLineR56
import Feit.HigherBSingletonDualInvolutionR56

/-! The original unequal involution application uses the constructed unique
line on its literal normal/Omega quotient and the order of its SAME faithful
dual matrix parameter. No separate epsilon/nontriviality or order-two premise
is supplied. The precise central-negative twist dictionary is now stated
for this actual inflated line. One retained prescribed-character factory
preserves exactly rho/theta/y and X/j/x/h/Y/P/Q. Actual original dual-model,
series/Jordan, constituent occurrence, Spin/cover trace and CE applicability
remain explicit. Equal-rank/order-four branches and full population are separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonCanonicalUnequalR56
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

/-- The constructed quotient line supplies the original twist to the
SAME prescribed occurring constituent. -/
theorem original_restriction
    (hodd : p ≠ 2)
    (spin : orthogonal k n →* OddOrthogonalSpinorTorusR34.SquareClasses k)
    (hTaylor : TaylorKernelStatement k n spin)
    (hreflection : ∀ a, spin (HigherBSingletonThirdPlaneR55.reflection k n a) =
      QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a)
    (hSL3 : Group.IsPerfect (SL(3,k)))
    {K Dual : Type} [Field K] [Group Dual]
    (u v : ℕ) (huv : u < v) (hK2 : (2 : K) ≠ 0)
    (rep : Dual →* (Matrix (Σ s : Bool, Fin (if s then 2*v else 2*u))
      (Σ s : Bool, Fin (if s then 2*v else 2*u)) K)ˣ)
    (y z : Dual)
    (hyMatrix : (rep y).val = HigherBSingletonUnequalRestrictionR56.parameter K u v)
    (hzMatrix : (rep z).val = -1)
    (dualSeries : Dual → Set (Irr D0))
    (hdualPartition : ∀ t w, ¬ IsConj t w → Disjoint (dualSeries t) (dualSeries w))
    (htwist : ∀ chi ∈ dualSeries y,
      chi.twist (HigherBSingletonQuotientLineR56.inflatedLine k n (ZMod p)
        spin hreflection hSL3 (CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two hodd)
        hTaylor) ∈ dualSeries (z*y))
    (theta : Irr D0) (htheta : theta ∈ dualSeries y)
    (rho : Irr S0)
    (hLiesAbove : Irr.LiesAbove (Subgroup.inclusion (omega_le_normal k n (ZMod p))) rho theta) :
    ∀ t : S0, theta (Subgroup.inclusion (omega_le_normal k n (ZMod p)) t) = rho t := by
  have h2 : (2 : k) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two hodd
  let epsilon := HigherBSingletonQuotientLineR56.quotientLine k n (ZMod p)
    spin hreflection hSL3 h2 hTaylor
  have hne : epsilon ≠ 1 := HigherBSingletonQuotientLineR56.quotientLine_ne_one
    k n (ZMod p) spin hreflection hSL3 h2 hTaylor
  exact HigherBSingletonUnequalPrescribedR56.original_restriction p k n
    hodd spin hTaylor hreflection hSL3 epsilon hne u v huv hK2 rep y z
    hyMatrix hzMatrix dualSeries hdualPartition htwist theta htheta rho hLiesAbove

/-- Derived order and the actual quotient line feed the retained
prescribed-character factory once, with its whole conclusion unchanged. -/
theorem exists_unequal_coordinate_cover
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
    {Dual Labels : Type} [Group Dual] (y : Dual)
    (jordan : B3ConnectedOriginalJordanR50.Source (I := Labels) y
      (MulAut.conjNormal phi0))
    (label : Labels) (hJordan : jordan.character label = theta)
    {K : Type} [Field K] (u v : ℕ) (huv : u < v) (hK2 : (2 : K) ≠ 0)
    (rep : Dual →* (Matrix (Σ t : Bool, Fin (if t then 2*v else 2*u))
      (Σ t : Bool, Fin (if t then 2*v else 2*u)) K)ˣ)
    (hrep : Function.Injective rep)
    (z : Dual)
    (hyMatrix : (rep y).val = HigherBSingletonUnequalRestrictionR56.parameter K u v)
    (hzMatrix : (rep z).val = -1)
    (dualSeries : Dual → Set (Irr D0))
    (hdualPartition : ∀ t w, ¬ IsConj t w → Disjoint (dualSeries t) (dualSeries w))
    (htwist : ∀ chi ∈ dualSeries y,
      chi.twist (HigherBSingletonQuotientLineR56.inflatedLine k n (ZMod p)
        spin hreflection hSL3 (CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two hodd)
        hTaylor) ∈ dualSeries (z*y))
    (htheta : theta ∈ dualSeries y)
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
  have h2 : (2 : k) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two hodd
  let epsilon := HigherBSingletonQuotientLineR56.quotientLine k n (ZMod p)
    spin hreflection hSL3 h2 hTaylor
  have hne : epsilon ≠ 1 := HigherBSingletonQuotientLineR56.quotientLine_ne_one
    k n (ZMod p) spin hreflection hSL3 h2 hTaylor
  have hy : orderOf y = 2 := HigherBSingletonDualInvolutionR56.original_order_two
    u v huv hK2 rep hrep y hyMatrix
  exact HigherBSingletonUnequalPrescribedR56.exists_unequal_coordinate_cover p k n
    L m hcard hodd spin hTaylor hreflection hSL3 canonical hinner hcanonicalField
    d hd8 a r hsr hr rho theta hLiesAbove y hy jordan label hJordan epsilon hne
    u v huv hK2 rep z hyMatrix hzMatrix dualSeries hdualPartition htwist htheta
    series hpartition perm hperm s hocc Fbasis hA hD hMiddle residue hpublished hCE
    C chi htrace
end Feit.HigherBSingletonCanonicalUnequalR56
