import Feit.E7OriginalQuotientBasicSetR50
import Feit.PrimeRegularPart

/-! The actual finite quotient surjects on prime-regular elements. This
is the retained CRT regular-part construction applied to a lift; no new
modular theorem or decomposition is assumed. The same original basic-set
consumer now takes only surjectivity of the original group quotient. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OriginalQuotientRegularR50
open NumberField OrdinaryCharacterAction ResidueBrauerCharacter IntegralFunctionBasis
open E7RationalSeriesBasicSetR44 SourceCyclicConductorR2 E7OriginalQuotientBasicSetR50

theorem primeRegularMap_surjective {G S : Type*} [Group G] [Finite G] [Group S]
    (pi : G →* S) (hpi : Function.Surjective pi) (ell : ℕ) (hell : ell.Prime) :
    Function.Surjective (primeRegularMap pi ell) := by
  intro y
  obtain ⟨x,hx⟩ := hpi y.val
  refine ⟨⟨primeRegularPart hell x,primeRegular_primeRegularPart hell x⟩,?_⟩
  apply Subtype.ext
  have hd : orderOf y.val ∣ orderOf x := by
    rw [←hx]
    exact orderOf_map_dvd pi x
  have hc : (orderOf y.val).Coprime (primaryOrderPart ell x) := by
    change (orderOf y.val).Coprime (ell ^ (orderOf x).factorization ell)
    exact y.property.pow_right _
  have hreg : orderOf y.val ∣ regularOrderPart ell x := by
    apply hc.dvd_of_dvd_mul_left
    rwa [primaryOrderPart_mul_regularOrderPart]
  have he := Nat.ModEq.of_dvd hreg (primeRegularCRTExponent_modEq_one hell x)
  change pi (x ^ primeRegularCRTExponent hell x)=y.val
  rw [map_pow,hx]
  simpa only [pow_one] using pow_eq_pow_of_modEq he (pow_orderOf_eq_one y.val)

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] {ell : ℕ} [Fact ell.Prime]
    (C : GlobalBrauerResidueConvention ell)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (pi : G →* N) (hpi : Function.Surjective pi)
    (B0 : Set (Irr G))
    (B : Set (Irr N))
    (ordinaryInflation : Selected B ≃ Selected B0)
    (brauerInflation :
      ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
        (C.primeRegularRootLift N) (seriesBlocks N C F B) ≃
      ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
        (C.primeRegularRootLift G) (sourceBlocks C F B0))
    (hOrdinary : ∀ i g, selectedCharacter (ordinaryInflation i) g =
      selectedCharacter i (pi g))
    (hBrauer : ∀ psi x,
      (brauerInflation psi).val.val x = psi.val.val (primeRegularMap pi ell x))
    (hCE : IsBasisOfLattice
      (fun i : Selected B0 => fun x : PrimeRegularElement (G := G) ell =>
        selectedCharacter i x.val)
      (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
        (C.primeRegularRootLift G) (sourceBlocks C F B0) => psi.val.val))

include hpi hOrdinary hBrauer hCE in
theorem original_quotient_basic_set_of_surjective : CEBasis N C F B := by
  exact E7OriginalQuotientBasicSetR50.original_quotient_basic_set N C F pi
    (primeRegularMap_surjective pi hpi ell (Fact.out : ell.Prime)) B0 B
    ordinaryInflation brauerInflation hOrdinary hBrauer hCE

variable {T : Type} (series : T → Set (Irr N))
    (hpartition : ∀ i j chi, chi ∈ series i → chi ∈ series j → i = j)
    (perm : A → T → T)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (s : T) (hB : B = series s) (chi : Irr N) (hchi : chi ∈ series s)
    (H : Subgroup A)
    (hinv : ∀ g : A, ∀ n : N, chi (MulAut.conjNormal g n) = chi n)
    (hSerre : C.SerreLatticeIndependenceInput)

/-- The original quotient basis supplies the actual stable block-basis record. -/
def original_quotient_block_basis_of_surjective : BlockBasisAt N H chi ell C := by
  have hbasis := original_quotient_basic_set_of_surjective N C F pi hpi B0 B
    ordinaryInflation brauerInflation hOrdinary hBrauer hCE
  rw [hB] at hbasis
  exact blockBasisAt N series hpartition perm hperm s chi hchi C F H hinv hSerre hbasis

set_option pp.maxSteps 20000 in
#check primeRegularMap_surjective
set_option pp.maxSteps 20000 in
#check original_quotient_basic_set_of_surjective
set_option pp.maxSteps 20000 in
#check original_quotient_block_basis_of_surjective
end Feit.E7OriginalQuotientRegularR50
