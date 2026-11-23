import Feit.HigherBSingletonOriginalMatchedR55
import Feit.E7NaturalFullActorCoverR43

/-! Attach the SAME singleton pair to the actual universal cover and full
character stabilizer. The R43 endpoint is generic: it has no E7 hypothesis.
The original factory is called once; both cover matrices are literally its
upper/lower pullbacks and the lower field is unchanged. Actual root/series
interpretation, full structural action, universal cover and normal trace
remain INTERNAL population obligations. No pair, extension or source result
is a public input, and no arbitrary nonuniversal cover is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonOriginalCoverR55
open Matrix NumberField CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open HigherBSingletonShortRootR54 HigherBSingletonCoreLineR54
open HigherBSingletonPrimeTorusLineR54 HigherBSingletonNormalizedLowerR54
open HigherBSingletonAmbientNormLiftR54 HigherBSingletonOriginalLowerR55
open CyclicComplexPairingR3 CyclicNormCarrier
open scoped MatrixGroups

private theorem center_of_faithful {A : Type} [Group A]
    (S : Subgroup A) [S.Normal]
    (hfaithful : Function.Injective (conjugationAction S)) :
    Subgroup.center S = ⊥ := by
  apply bot_unique
  intro z hz
  change z = 1
  apply Subtype.ext
  apply hfaithful
  change conjugationAction S (z : A) = conjugationAction S (1 : A)
  rw [map_one]
  change (z : A) ∈ (conjugationAction S).ker
  rw [conjugationAction_ker]
  apply Subgroup.mem_centralizer_iff.mpr
  intro x hx
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨x, hx⟩)

variable (F L k : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Field k] [Finite k] [Algebra k L] [Algebra.IsAlgebraic k L]
  (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m))
  [Algebra F k] [Algebra.IsAlgebraic F k]
  {A : Type} [Group A] [Finite A]
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A)

/-- Construct one original pair, then its literal universal pullback with the full actor. -/
theorem exists_original_cover
    (hiota : Function.Injective iota)
    (d : (field F L 2)ˣ) (hd8 : orderOf d = 8)
    (p : ℕ) [CharP k p] (hp : p.Prime) (hodd : Odd p)
    (phi : A)
    (hfield : ∀ g : GL (Fin 3) k,
      phi * iota (g, 1) =
        iota (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom g, 1) * phi)
    (hroot : ∀ t : k,
      phi * iota (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd t)) =
        iota (1, (shortHom (F := k)).rangeRestrict
          (Multiplicative.ofAdd (qFrobeniusEquiv F k t))) * phi)
    (S D : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (hSL : ∀ M : SL(3, k), iota (SpecialLinearGroup.toGL M, 1) ∈ S)
    (hBD : base (coefficient F L k m hcard) (basis F L 2 (by decide)) iota d ≤ D)
    (hsplit : D.IsComplement' (Subgroup.zpowers phi))
    (horder : orderOf phi = 2 * m)
    (a r : ℕ) (hsr : 2 * m = 2 ^ a * r)
    (hr : Odd r) (rho : Irr S) (theta : Irr D)
    (hrestriction : ∀ z : S, theta (Subgroup.inclusion hSD z) = rho z)
    (hrational : theta.field = ⊥)
    (hfixed : ∀ z : D, theta (MulAut.conjNormal phi z) = theta z)
    {T : Type} (series : T → Set (Irr D))
    (hpartition : ∀ i j (chi : Irr D), chi ∈ series i → chi ∈ series j → i = j)
    (perm : A → T → T)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (s : T) (hocc : theta ∈ series s)
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hMiddle : BrauerRealisationInput (overgroup D phi (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput D)
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis D (residue ell hell) Fbasis (series s))
    (hiotaD : ∀ v, iota v ∈ D)
    (spinor : D →* OddOrthogonalSpinorTorusR34.SquareClasses k)
    (hspin : ∀ g : GL (Fin 3) k,
      spinor ⟨iota (g, 1), hiotaD _⟩ =
        QuotientGroup.mk' (Squares (k := k)) (GeneralLinearGroup.det g))
    (hkernel : spinor.ker = S.subgroupOf D)
    (hnoncomm : ¬ IsMulCommutative S)
    (hfaithful : Function.Injective (conjugationAction S))
    (hfull : Function.Surjective (conjugationAction S))
    {U : Type} [Group U] [Finite U]
    (C : UniversalPerfectCentralCover U S)
    (chi : OrdinaryIrreducibleCharacter U)
    (htrace : ∀ u, chi.character u = rho.realization.character (C.projection u)) :
    ∃ X : CharacterExtensions S rho, ∃ j : Fin (2 ^ a), ∃ x : kˣ,
      let h := ambientTorus F L k m hcard iota (x, 1) * phi
      let f := coefficient F L k m hcard
      let b := basis F L 2 (by decide)
      ∃ Y : carrier (base f b iota d) h →* ℂˣ,
      ∃ P : CyclotomicMatchedPairData S (carrier (base f b iota d) h)
        rho.realization (conjugationImage S),
      ∃ Q : CyclotomicMatchedPairRealization U chi chi.automorphismStabilizer,
        (∀ z : D, X (z : A) = theta z) ∧
        X.val.field ≤ cyclotomicField (8 * 2 ^ a * p) ∧
        h * phi⁻¹ ∈ S ∧
        S ⊓ carrier (base f b iota d) h = (lowerMap f b iota d).range ∧
        Y (generator (base f b iota d) h) = complexRoot (8 * 2 ^ a) ^ (j : ℕ) ∧
        P.alpha.field = cyclotomicField (8 * p) ∧
        P.upperDimension = X.val.realization.degree ∧
        HEq P.upper (hA.realise X.val.realization).representation ∧
        P.lowerDimension = 1 ∧
        HEq P.lower (CyclotomicLinearCharacter.representation Y) ∧
        conjugationImage S = rho.realization.automorphismStabilizer ∧
        Q.pair.alpha.field = cyclotomicField (8 * p) ∧
        HEq Q.pair.upper
          (P.upper.comp (UniversalSemidirectPullback.projection S C)) ∧
        HEq Q.pair.lower
          (P.lower.comp (MatchedSurjectivePullback.lowerMap
            (UniversalSemidirectPullback.projection S C)
            (carrier (base f b iota d) h))) := by
  classical
  obtain ⟨X, j, x, Y, P, htheta, hX, hcoset, hI, hy, hf, hdim, hupper, hdimL, hlower⟩ :=
    HigherBSingletonOriginalMatchedR55.exists_original_matched
      F L k m hcard iota hiota d hd8 p hp hodd phi hfield hroot
      S D hSD hSL hBD hsplit horder a r hsr hr rho theta hrestriction
      hrational hfixed series hpartition perm hperm s hocc Fbasis hA hD hMiddle
      residue hpublished hCE hiotaD spinor hspin hkernel hnoncomm hfaithful
  have hS : Subgroup.center S = ⊥ := center_of_faithful S hfaithful
  let Q := E7NaturalFullActorCoverR43.realization P hfull C hS chi htrace
  refine ⟨X, j, x, Y, P, Q, htheta, hX, hcoset, hI, hy, hf, hdim,
    hupper, hdimL, hlower, E7NaturalFullActorCoverR43.full_actor P hfull, ?_,
    HEq.rfl, HEq.rfl⟩
  exact (E7NaturalFullActorCoverR43.realization_lower_field P hfull C hS chi htrace).trans hf
end Feit.HigherBSingletonOriginalCoverR55
