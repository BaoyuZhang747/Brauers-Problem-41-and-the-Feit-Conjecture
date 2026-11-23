import Feit.HigherBSingletonOriginalCoverR55
import Feit.HigherBSingletonCanonicalActorR55

/-! The original singleton cover construction on the literal split-Q
SO semidirect prime-Frobenius model, with its actual Omega commutator.
All embedding, normality, covariance, complement, period, spinor-kernel,
noncommutativity and full faithful action hypotheses of OriginalCover are
derived here. The published same-form spinor/canonical dictionaries and
actual Spin cover, theta, series and normal trace remain explicit INTERNAL
application data. No arbitrary ambient model or chosen matched pair enters. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonCoordinateCoverR55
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

/-- One actual SL3 transvection rules out commutativity through the same injection. -/
private theorem omega_noncommutative
    (spin : orthogonal k n →* OddOrthogonalSpinorTorusR34.SquareClasses k)
    (hk2 : (2 : k) ≠ 0) (hTaylor : TaylorKernelStatement k n spin)
    (hreflection : ∀ a, spin (HigherBSingletonThirdPlaneR55.reflection k n a) =
      QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a)
    (hSL3 : Group.IsPerfect (SL(3,k))) : ¬ IsMulCommutative S0 := by
  classical
  let f : SL(3,k) →* A0 := (i0).comp
    (SpecialLinearGroup.toGL.prod (1 : SL(3,k) →* (shortHom (F := k)).range))
  have hf (M : SL(3,k)) : f M ∈ S0 :=
    special_mem_omega k n (ZMod p) spin hk2 hTaylor hreflection hSL3 M
  let j := f.codRestrict S0 hf
  have hj : Function.Injective j := by
    intro x y h
    apply SpecialLinearGroup.toGL_injective
    exact congrArg Prod.fst (iota_injective k n (ZMod p) (congrArg Subtype.val h))
  intro hcomm
  letI : IsMulCommutative S0 := hcomm
  letI : IsMulCommutative (SL(3,k)) := isMulCommutative_iff.mpr (fun x y => hj (by
    rw [map_mul, map_mul, mul_comm' (j x) (j y)]))
  have hu : SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 1 by decide) (1 : k)
      ∈ Subgroup.center (SL(3,k)) := by
    apply Subgroup.mem_center_iff.mpr
    intro v
    exact mul_comm' _ _
  exact one_ne_zero ((SpecialLinearGroup.transvection_mem_center_iff
    (show (0 : Fin 3) ≠ 1 by decide) (1 : k)).mp hu)

/-- One original cover factory, with every structural model hypothesis constructed. -/
theorem exists_coordinate_cover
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
    (hrational : theta.field = ⊥)
    (hfixed : ∀ z : D0, theta (MulAut.conjNormal phi0 z) = theta z)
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
  classical
  have hk2 : (2 : k) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two hodd
  have hSL (M : SL(3,k)) : i0 (SpecialLinearGroup.toGL M, 1) ∈ S0 :=
    special_mem_omega k n (ZMod p) spin hk2 hTaylor hreflection hSL3 M
  have hBD : base (coefficient (ZMod p) L k m hcard)
      (basis (ZMod p) L 2 (by decide)) i0 d ≤ D0 := by
    intro z hz
    rw [base_eq_range] at hz
    obtain ⟨v, rfl⟩ := hz
    exact iota_mem_normal k n (ZMod p) _
  exact HigherBSingletonOriginalCoverR55.exists_original_cover
    (ZMod p) L k m hcard i0 (iota_injective k n (ZMod p)) d hd8
    p (Fact.out : p.Prime) ((Fact.out : p.Prime).odd_of_ne_two hodd)
    phi0 (field_covariance k n (ZMod p)) (root_covariance k n (ZMod p))
    S0 D0 (omega_le_normal k n (ZMod p)) hSL hBD
    (normal_complement k n (ZMod p)) (phi_order k n (ZMod p) m hcard)
    a r hsr hr rho theta hrestriction hrational hfixed series hpartition perm hperm s hocc
    Fbasis hA hD hMiddle residue hpublished hCE (iota_mem_normal k n (ZMod p))
    (HigherBSingletonNormalSpinorR55.spinor k n (ZMod p) spin)
    (HigherBSingletonNormalSpinorR55.spinor_iota k n (ZMod p) spin hreflection hSL3)
    (spinor_kernel k n (ZMod p) spin hk2 hTaylor)
    (omega_noncommutative p k n spin hk2 hTaylor hreflection hSL3)
    (HigherBSingletonCanonicalActorR55.conjugation_injective p k n canonical hodd hinner hcanonicalField)
    (HigherBSingletonCanonicalActorR55.conjugation_surjective p k n canonical hodd hinner hcanonicalField)
    C chi htrace
end Feit.HigherBSingletonCoordinateCoverR55
