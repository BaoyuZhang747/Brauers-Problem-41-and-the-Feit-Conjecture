import Feit.HigherBSingletonCoordinateCoverR55
import Feit.B3ConnectedOriginalJordanR50

/-! Original singleton involution branch, odd_type_b_quasiisolated.tex415-450.
The literal normal subgroup of the split-Q model supplies its own nontrivial
involution. The retained generic connected-centre Jordan/SV argument derives
rationality and positive-field fixation of the SAME selected theta.
Actual canonical Jordan, ordered unipotent labels, dual rational/positive
field identification, Spin/restriction/trace and CE applicability remain
explicit original data. The order-four case is not asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonInvolutionJordanR56
open Matrix NumberField CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open HigherBSingletonShortRootR54 HigherBSingletonCoreLineR54
open HigherBSingletonPrimeTorusLineR54 HigherBSingletonNormalizedLowerR54
open HigherBSingletonAmbientNormLiftR54 HigherBSingletonOriginalLowerR55
open HigherBSingletonSplitOrthogonalR55 HigherBSingletonOrthogonalFieldModelR55
open HigherBSingletonOriginalOmegaR55 CyclicComplexPairingR3 CyclicNormCarrier
open scoped MatrixGroups

private theorem fields_of_same_character {T Dual Labels : Type}
    [Group T] [Finite T] [Group Dual]
    (phi : MulAut T) (y : Dual) (hy : orderOf y = 2)
    (jordan : B3ConnectedOriginalJordanR50.Source (I := Labels) y phi)
    (label : Labels) (theta : Irr T) (hJordan : jordan.character label = theta)
    (t : T) (ht : t ^ 2 = 1) (hne : t ≠ 1) :
    theta.field = ⊥ ∧ ∀ z : T, theta (phi z) = theta z := by
  subst theta
  exact ⟨B3ConnectedOriginalJordanR50.original_field_eq_bot y phi jordan hy t ht hne label,
    B3ConnectedOriginalJordanR50.original_positive_field_fixed y phi jordan label⟩

private theorem with_character_fields {T : Type} [Group T]
    (theta : Irr T) (phi : MulAut T) {P : Prop}
    (hfields : theta.field = ⊥ ∧ ∀ z : T, theta (phi z) = theta z)
    (next : theta.field = ⊥ → (∀ z : T, theta (phi z) = theta z) → P) : P :=
  next hfields.1 hfields.2

variable (p : ℕ) [Fact p.Prime]
  (k : Type) [Field k] [Finite k] [CharP k p]
  [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] (n : ℕ)

local notation "A0" => Model k n (ZMod p)
local notation "S0" => omega k n (ZMod p)
local notation "D0" => normal k n (ZMod p)
local notation "i0" => iota k n (ZMod p)
local notation "phi0" => phi k n (ZMod p)

local instance omegaNormal : (S0).Normal := omega_normal k n (ZMod p)

/-- The literal third-pair involution supplies the even exponent needed by SV.
The original dual parameter, ordered label and canonical Jordan data stay fixed. -/
theorem involution_character_fields
    (hodd : p ≠ 2) {Dual Labels : Type} [Group Dual]
    (y : Dual) (hy : orderOf y = 2)
    (jordan : B3ConnectedOriginalJordanR50.Source (I := Labels) y
      (MulAut.conjNormal phi0))
    (label : Labels) (theta : Irr D0) (hJordan : jordan.character label = theta) :
    theta.field = ⊥ ∧ ∀ z : D0, theta (MulAut.conjNormal phi0 z) = theta z := by
  classical
  let f : kˣ →* D0 :=
    ((i0).comp (OddOrthogonalThirdTorusR34.third.prod
      (1 : kˣ →* (shortHom (F := k)).range))).codRestrict D0
        (fun a => iota_mem_normal k n (ZMod p) _)
  have hf : Function.Injective f := by
    intro x z he
    have hv : i0 (OddOrthogonalThirdTorusR34.third x, 1) =
        i0 (OddOrthogonalThirdTorusR34.third z, 1) := congrArg Subtype.val he
    apply OddOrthogonalThirdTorusR34.third_injective
    exact congrArg Prod.fst (iota_injective k n (ZMod p) hv)
  have ht : (f (-1)) ^ 2 = 1 := by
    rw [← map_pow]
    simp
  have hne : f (-1) ≠ 1 := by
    intro he
    have hu : (-1 : kˣ) = 1 := hf (he.trans (map_one f).symm)
    have hv : (-1 : k) = 1 := congrArg (fun a : kˣ => (a : k)) hu
    have hh := congrArg (fun a : k => (1 : k) + a) hv
    have hk2 : (2 : k) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two hodd
    apply hk2
    simpa only [add_neg_cancel, ← two_mul, mul_one] using hh.symm
  exact fields_of_same_character (MulAut.conjNormal phi0) y hy
    jordan label theta hJordan (f (-1)) ht hne

/-- The SAME original involution character feeds the coordinate-cover factory once.
Rationality and positive-field fixation are deductions, not inputs. -/
theorem exists_involution_coordinate_cover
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
    (hrestriction : ∀ z : S0, theta (Subgroup.inclusion (omega_le_normal k n (ZMod p)) z) = rho z)
    {Dual Labels : Type} [Group Dual] (y : Dual) (hy : orderOf y = 2)
    (jordan : B3ConnectedOriginalJordanR50.Source (I := Labels) y
      (MulAut.conjNormal phi0))
    (label : Labels) (hJordan : jordan.character label = theta)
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
  refine with_character_fields theta (MulAut.conjNormal phi0) ?_ ?_
  · exact involution_character_fields p k n hodd y hy jordan label theta hJordan
  intro hrational hfixed
  exact HigherBSingletonCoordinateCoverR55.exists_coordinate_cover p k n
    L m hcard hodd spin hTaylor hreflection hSL3 canonical hinner hcanonicalField
    d hd8 a r hsr hr rho theta hrestriction hrational hfixed
    series hpartition perm hperm s hocc Fbasis hA hD hMiddle residue hpublished hCE
    C chi htrace
end Feit.HigherBSingletonInvolutionJordanR56
