import Feit.B3UnitaryOddExtensionR44
import Feit.B3UnitaryOddUpperR44

/-! Original unitary q=3(mod4) matched conclusion with its upper character
now constructed from the actual odd duality. The same selected X, its
Brauer model, original quotient/torus and covering map are used in all
three lower-field cases. No chosen X, same-field equality, upper bound,
lower pair or matching conclusion is supplied. Actual U4, original duality,
degree/ramification, geometric embeddings and full-stabilizer specialization
remain explicit; this is not an unconditional six-character census. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3UnitaryFromOddSourceR44
open Matrix NumberField
open scoped MatrixGroups
open E6CyclicSubgroupR38 B3UnitaryQuotientProductR44
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

theorem original_matched
    {F K N S A E : Type*} [Field F] [Finite F] [Field K] [Finite K]
    [Group N] [Group S] [Group A] [Finite A] [Group E] [Finite E]
    (j : SL(2, K) × SL(2, F) →* N) (pi : N →* S)
    (hpiSurj : Function.Surjective pi)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1)
    (hpi : ∀ n, pi n = 1 ↔ n = 1 ∨ n = j (diagonalHom (-1), 1))
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hFcard : Nat.card F = p) (hK : Nat.card K = p ^ 2)
    (hmod4 : p % 4 = 3)
    (hno : p % 8 = 3 → ∀ s : S, orderOf s ≠ 8 * p)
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
    [IsCyclic (A ⧸ S0)] (hoddQuot : Odd (Nat.card (A ⧸ S0)))
    (hA : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : S0,
      rho.character (conjugationAction S0 a n) = rho.character n)
    (beta : MulAut A) (hbeta : S0.map beta.toMonoidHom = S0)
    (hdual : ∀ n : S0,
      rho.character (CharacterExtensions.subgroupAut S0 beta hbeta n) = star (rho.character n))
    (hquot : ∀ a : A, QuotientGroup.mk' S0 (beta a) = QuotientGroup.mk' S0 a)
    (hdegree : Module.finrank ℚ rho.field ≤ 2)
    (hbase : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ¬ ell ∣ p →
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 rho.field) = 1)
    {D : Type*} [Group D] [Algebra F K]
    (block : GL B3UnitaryEightOriginalR43.Index F →* D)
    (theta : D →* OddOrthogonalSpinorTorusR34.SquareClasses F)
    (hSL3 : Group.IsPerfect (SpecialLinearGroup (Fin 3) F))
    (hblock : Function.Injective block)
    (omega : theta.ker →* S0) (homega : Function.Injective omega)
    (hprimeFixed : ∀ t : theta.ker, Commute g ((omega t : S0) : A))
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) 8)
    (cover : E →* A) (L : Subgroup E) [L.Normal] (spin : N ≃* L)
    (hcover : ∀ n : N, cover (spin n : E) = (e (pi n) : A)) :
    ∃ X : CharacterExtensions S0 (Irr.ofOrdinary rho), X.val.field = rho.field ∧
    ∃ c : ℕ, (c = 8 * p ∨ c = 4 * p ∨ c = 8) ∧
    ∃ M : Subgroup A, M < S0 ∧
    ∃ hLN : L ≤ S0.comap cover,
    ∃ hsurj : Function.Surjective (MatchedSurjectivePullback.normalMap cover L S0 hLN),
    ∃ P : CyclotomicMatchedPairData L ((CyclicNormCarrier.carrier M g).comap cover)
      (rho.pullback (MatchedSurjectivePullback.normalMap cover L S0 hLN) hsurj)
      (conjugationImage L),
      P.alpha.field = cyclotomicField c ∧
      P.upperDimension = X.val.realization.degree ∧
      HEq P.upper ((hA.realise X.val.realization).representation.comp cover) ∧
      P.lowerDimension = 1 := by
  obtain ⟨X,hfields,hXField,hdualX⟩ := B3UnitaryOddUpperR44.exists_same_field_upper
    S0 hoddQuot rho hA hinv beta hbeta hdual hquot p hp hdegree hbase
  refine ⟨X,hfields,?_ ⟩
  exact B3UnitaryOddExtensionR44.original_matched_cases
    j pi hpiSurj hker hpi p hp hodd hFcard hK hmod4 hno phi phiN hfieldSquare
    coordinate psi hFrobenius f iota hTd hF sigma hroot hnoncomm S0 e g hcomp haction
    hcentral rho X (hA.realise X.val.realization).representation
    (fun a => ((hA.realise X.val.realization).affords a).trans
      (congrFun X.val.realization_character a)) hXField hfields hdegree
    block theta hSL3 hblock omega homega hprimeFixed zeta hzeta cover L spin hcover

end Feit.B3UnitaryFromOddSourceR44
