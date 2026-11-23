import Feit.B3UnitaryProductOriginalMatchedR44
import Feit.B3OriginalTorusCoordinatesR44

/-! The original unitary lower source on the SAME Spin quotient and
ordinary field automorphism. The retained (x,x^p) coordinate calculation
fixes the actual embedded quadratic-field torus; root parameter 1 is fixed
by the literal prime-field ring map. The actual quotient square descends
both identities, supplying the fixed-generator inputs of the passed
unitary matched construction. No torus-fixed, root-fixed or matched
conclusion is supplied. Actual Spin/torus/positive-field identifications
and the prior paired upper field remain source applicability obligations.
psi is an automorphism of point groups, not a Frobenius scheme automorphism. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3UnitaryOriginalFieldR44
open scoped MatrixGroups
open E6CyclicSubgroupR38 B3UnitaryQuotientProductR44
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

theorem original_realization
    {F K N S A E : Type*} [Field F] [Field K] [Finite K]
    [Group N] [Group S] [Group A] [Finite A] [Group E] [Finite E]
    (j : SL(2, K) × SL(2, F) →* N) (pi : N →* S)
    (hpiSurj : Function.Surjective pi)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1)
    (hpi : ∀ n, pi n = 1 ↔ n = 1 ∨ n = j (diagonalHom (-1), 1))
    (p B : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hK : Nat.card K = p ^ 2) (hB : B = 4 ∨ B = 8)
    (hresidue : B = 8 → p % 8 = 7)
    (phi : MulAut S)
    (phiN : MulAut N) (hfieldSquare : ∀ n, pi (phiN n) = phi (pi n))
    {L0 T : Type*} [Field L0] [Algebra K L0] [CommGroup T]
    (coordinate : T ≃* (L0ˣ × L0ˣ)) (psi : MulAut T)
    (hFrobenius : ∀ t, coordinate (psi t) =
      SwappedFiniteFieldNorm.action p (coordinate t))
    (f : ℕ) (iota : fixedTorus psi f →* N)
    (hTd : ∀ d, iota (B3OriginalTorusCoordinatesR44.finiteDiagonal p hK
      coordinate psi hFrobenius f d) = j (diagonalHom d, 1))
    (hF : ∀ t, phiN (iota t) = iota (torusAutomorphism psi f t))
    (sigma : F →+* F)
    (hroot : ∀ u : F, phiN (j (1, SL2BruhatCoordinatesR19.upperHom (Multiplicative.ofAdd u))) =
      j (1, SL2BruhatCoordinatesR19.upperHom (Multiplicative.ofAdd (sigma u))))
    (hnoncomm : ¬ IsMulCommutative S)
    (S0 : Subgroup A) [S0.Normal] (e : S ≃* S0) (g : A)
    (hcomp : S0.IsComplement' (Subgroup.zpowers g))
    (haction : ∀ s : S, (e (phi s) : A) = g * (e s : A) * g⁻¹)
    (hcentral : Subgroup.centralizer (S0 : Set A) = ⊥)
    (rho : OrdinaryIrreducibleCharacter S0)
    (X : CharacterExtensions S0 (Irr.ofOrdinary rho))
    {r : ℕ} (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)
    (hXField : X.val.field ≤ cyclotomicField (B * p))
    (cover : E →* A) (L : Subgroup E) [L.Normal] (spin : N ≃* L)
    (hcover : ∀ n : N, cover (spin n : E) = (e (pi n) : A)) :
    ∃ u : S, orderOf u = B * p ∧
    ∃ M : Subgroup A, M = Subgroup.zpowers (e u : A) ∧ M < S0 ∧
    ∃ hLN : L ≤ S0.comap cover,
    ∃ hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L S0 hLN),
    ∃ P : CyclotomicMatchedPairData L ((CyclicNormCarrier.carrier M g).comap cover)
      (rho.pullback (MatchedSurjectivePullback.normalMap cover L S0 hLN) hsurj)
      (conjugationImage L),
      P.alpha.field = cyclotomicField (B * p) ∧
      P.upperDimension = r ∧ HEq P.upper (R.comp cover) ∧ P.lowerDimension = 1 := by
  have hT : ∀ d : Kˣ, phi (quotientCarrier j pi (d, 1)) = quotientCarrier j pi (d, 1) := by
    intro d
    have hn : phiN (j (diagonalHom d, 1)) = j (diagonalHom d, 1) := by
      rw [← hTd d, hF, B3OriginalTorusCoordinatesR44.finiteDiagonal_fixed]
    have he := congrArg pi hn
    rw [hfieldSquare] at he
    simpa [quotientCarrier, carrier] using he
  have hU : phi (quotientCarrier j pi (1, Multiplicative.ofAdd (1 : F))) =
      quotientCarrier j pi (1, Multiplicative.ofAdd (1 : F)) := by
    have hn : phiN (j (1, SL2BruhatCoordinatesR19.upperHom (Multiplicative.ofAdd (1 : F)))) =
        j (1, SL2BruhatCoordinatesR19.upperHom (Multiplicative.ofAdd (1 : F))) := by
      simpa only [map_one] using hroot 1
    have he := congrArg pi hn
    rw [hfieldSquare] at he
    simpa [quotientCarrier, carrier] using he
  exact B3UnitaryProductOriginalMatchedR44.exists_original_matched
    j pi hpiSurj hker hpi p B hp hodd hK hB hresidue phi hT hU hnoncomm
    S0 e g hcomp haction hcentral rho X R hR hXField cover L spin hcover

end Feit.B3UnitaryOriginalFieldR44
