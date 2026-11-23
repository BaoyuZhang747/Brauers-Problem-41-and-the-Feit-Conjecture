import Feit.SourceCyclicIntegralDetector
import Feit.FixedGlobalPublishedReductionInputsR2
import Feit.FixedGlobalBrauerTransportR2
import Feit.BlockBrauerBasisTransportR2

/-! The cyclic source detector from one fixed global Brauer convention and
one actual stable union of blocks. Its single global ordinary/basic-set premise
precedes the arbitrary extension X. The common finite coefficient field, prime,
localization, residue embeddings, compatible local root inverse, local Brauer
function set and its stability and basis are all constructed in the proof.
Only the precise reviewed published realization, lattice-independence and
stable-reduction trace propositions remain explicit. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.GlobalCyclicBlockDetectorR2

open NumberField NumberFieldModularSystem OrdinaryCharacterAction
open ResidueBrauerCharacter IntegralFunctionBasis CyclicSemidirectDetectorGeometry
open FixedGlobalResidueLocalSystem

variable {A : Type} [Group A] [Finite A]

/-- Literal source groups and one global block-union basis suffice for every
prescribed extension. There is no local diagram or all-system basis input. -/
theorem characterField_unramified
    (N : Subgroup A) [N.Normal] (φ : A)
    (hsplit : N.IsComplement' (Subgroup.zpowers φ))
    (a b m : ℕ) (ho : orderOf φ = (2 ^ a * 3 ^ b) * m)
    (hm : (2 ^ a * 3 ^ b).Coprime m)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ.Coprime (2 ^ a * 3 ^ b))
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (C : GlobalBrauerResidueConvention ℓ)
    (hL : C.SerreLatticeIndependenceInput)
    (htrace : C.NavarroStableTraceInput N) :
    let B := overgroup N φ (2 ^ a * 3 ^ b)
    let H := complement φ m
    letI := overgroup_normal N φ hsplit (2 ^ a * 3 ^ b)
    ∀ (ℬ : Set (Irr N)) (U : Set (ModularBlocks.Block C.field N))
      (_hℬ : IsStable ((MulAut.conjNormal : A →* MulAut N).comp H.subtype) ℬ)
      (_hU : ∀ g : H, ∀ e ∈ U, ModularBlocks.mapBlock (MulAut.conjNormal (g : A)) e ∈ U)
      (_hbase : IsBasisOfLattice
        (fun i : Selected ℬ => fun n : PrimeRegularElement (G := N) ℓ =>
          selectedCharacter i n.val)
        (fun ψ : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ℓ.Prime)
          (C.primeRegularRootLift N) U => ψ.val.val))
      (ρ : Irr N) (_hρ : ρ ∈ ℬ)
      (_hinv : ∀ g : A, ∀ n : N, ρ (MulAut.conjNormal g n) = ρ n)
      (α : Irr B)
      (_hαρ : ∀ n : N, α ⟨n.val, (show N ≤ B from le_sup_left) n.property⟩ = ρ n)
      (_he : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 α.field) = 1)
      (X : CharacterExtensions B α),
      (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  dsimp only
  let B := overgroup N φ (2 ^ a * 3 ^ b)
  let H := complement φ m
  let := overgroup_normal N φ hsplit (2 ^ a * 3 ^ b)
  intro ℬ U hℬ hU hbase ρ hρ hinv α hαρ he X
  let D := CommonDetectorCoefficientField.choose X.val (selectedCharacter (B := ℬ)) hA hN
  let F := D.normalFamily.field
  let P := prime F C.reduction
  let : P.IsMaximal := prime_maximal F C.reduction ℓ
  let : P.LiesOver (Ideal.span {(ℓ : ℤ)}) := prime_liesOver F C.reduction ℓ
  let := localAlgebra F C.reduction
  let := residueAlgebra F C.reduction
  let := residueTower F C.reduction
  let : CharP (residueField F P) ℓ :=
    characteristic_of_liesOver F P (Fact.out : ℓ.Prime)
  let : NeZero D.normalFamily.index := ⟨D.normalFamily.index_pos.ne'⟩
  let r := FixedGlobalBrauerTransportR2.localPrimeRegularRootLift
    F C.reduction (Fact.out : ℓ.Prime) N (m := D.normalFamily.index) D.normal_card_dvd
  let S := ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ℓ.Prime) r U
  have hS : ∀ g : H, ∀ ψ ∈ S, (MulAut.conjNormal (g : A) : MulAut N) • ψ ∈ S :=
    ModularBlocks.brauerFunctions_stable (Fact.out : ℓ.Prime) r
      ((MulAut.conjNormal : A →* MulAut N).comp H.subtype) U hU
  have hlocalbase : IsBasisOfLattice
      (fun i : Selected ℬ => fun n : PrimeRegularElement (G := N) ℓ =>
        selectedCharacter i n.val) (fun ψ : S => ψ.val.val) := by
    apply (ModularBlocks.block_basicSet_iff_of_character_eq (Fact.out : ℓ.Prime)
      r (C.primeRegularRootLift N) U _ ?_).mpr hbase
    intro c
    exact FixedGlobalBrauerTransportR2.character_local_eq_global_of_cyclotomic
      F C.reduction (Fact.out : ℓ.Prime) (m := D.normalFamily.index) D.normal_card_dvd
      r (C.primeRegularRootLift N) (SimpleRepresentationClasses.representation C.field N c)
  exact SourceCyclicIntegralDetector.characterField_unramified N φ hsplit
    a b m ho hm ℓ hℓ hA α X ℬ D P C.field he hℬ ρ hρ hinv hαρ
    (hL F) r (htrace F r) S hS hlocalbase

end Feit.GlobalCyclicBlockDetectorR2
