import Feit.LiteralOrdinaryAbelianDetector
import Feit.FixedGlobalPublishedReductionInputsR2
import Feit.BlockBrauerBasisTransportR2
import Feit.FixedGlobalBrauerTransportR2

/-! The abelian two-group detector over one fixed global Brauer convention.
The ordinary set and actual modular block union are specified only in that
convention. A common finite coefficient field for the prescribed X and the
ordinary family, its contracted prime, local root inverse and stable lattice
are constructed internally. Actual global/local Brauer-character equality
transfers the one source integer basis to that finite system.

Only the previously reviewed published realization, lattice independence and
stable reduction trace inputs remain explicit. No all-system basic-set premise,
selected fixed modular class, coefficient, or inertia conclusion is supplied. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.GlobalOrdinaryAbelianDetectorR2

open NumberField NumberFieldModularSystem OrdinaryCharacterAction
open ResidueBrauerCharacter IntegralFunctionBasis SimpleRepresentationClasses
open FixedGlobalResidueLocalSystem

variable {A : Type} [Group A] [Finite A]
  (N B : Subgroup A) [N.Normal] [B.Normal] (hNB : N ≤ B)
  [IsMulCommutative (A ⧸ B)] [IsCyclic (B ⧸ N.subgroupOf B)]
  (α : Irr B) (X : CharacterExtensions B α)
  (H : Subgroup A)
  (ℓ : ℕ) [Fact ℓ.Prime] (C : GlobalBrauerResidueConvention ℓ)

include hNB in
/-- For a rational middle character and an abelian two-group upper quotient,
one literal stable global block-union basic set excludes ramification of the
same prescribed extension X at the chosen odd prime. All finite coefficient
and basis-transport data are constructed from this one fixed convention. -/
theorem characterField_unramified
    (hQ : IsPGroup 2 (A ⧸ B)) (hHtwo : IsPGroup 2 H)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hSerre : C.SerreLatticeIndependenceInput)
    (hNavarro : C.NavarroStableTraceInput N)
    (hrational : α.field = ⊥) (hℓtwo : ℓ ≠ 2)
    (hH : Function.Surjective ((QuotientGroup.mk' B).comp H.subtype))
    (ℬ : Set (Irr N))
    (hℬ : IsStable ((MulAut.conjNormal : A →* MulAut N).comp H.subtype) ℬ)
    (ρ : Irr N) (hρ : ρ ∈ ℬ)
    (hinv : ∀ g : A, ∀ n : N, ρ (MulAut.conjNormal g n) = ρ n)
    (hαρ : ∀ n : N, α ⟨n.val, hNB n.property⟩ = ρ n)
    (U : Set (ModularBlocks.Block C.field N))
    (hU : ∀ g : H, ∀ b ∈ U,
      ModularBlocks.mapBlock (MulAut.conjNormal (g : A) : MulAut N) b ∈ U)
    (hbase : IsBasisOfLattice
      (fun i : Selected ℬ => fun n : PrimeRegularElement (G := N) ℓ =>
        selectedCharacter i n.val)
      (fun φ : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ℓ.Prime)
        (C.primeRegularRootLift N) U => φ.val.val)) :
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  let D := CommonDetectorCoefficientField.choose X.val
    (selectedCharacter (B := ℬ)) hA hN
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
    F C.reduction (Fact.out : ℓ.Prime) N
    (m := D.normalFamily.index) D.normal_card_dvd
  let L := stableIntegralLattice (localRing F P) D.ambientRepresentation
  let S := ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ℓ.Prime) r U
  have hchar : ∀ c : Class C.field N,
      ResidueBrauerCharacter.character (K := ℂ) r (representation C.field N c) =
        ResidueBrauerCharacter.character (K := ℂ) (C.primeRegularRootLift N)
          (representation C.field N c) := by
    intro c
    exact FixedGlobalBrauerTransportR2.character_local_eq_global_of_cyclotomic
      F C.reduction (Fact.out : ℓ.Prime) (m := D.normalFamily.index)
      D.normal_card_dvd r (C.primeRegularRootLift N) (representation C.field N c)
  have hlocalbase : IsBasisOfLattice
      (fun i : Selected ℬ => fun n : PrimeRegularElement (G := N) ℓ =>
        selectedCharacter i n.val) (fun φ : S => φ.val.val) :=
    (ModularBlocks.block_basicSet_iff_of_character_eq (Fact.out : ℓ.Prime)
      r (C.primeRegularRootLift N) U _ hchar).mpr hbase
  have hS : ∀ g : H, ∀ φ ∈ S,
      (MulAut.conjNormal (g : A) : MulAut N) • φ ∈ S :=
    ModularBlocks.brauerFunctions_stable (Fact.out : ℓ.Prime) r
      ((MulAut.conjNormal : A →* MulAut N).comp H.subtype) U hU
  exact LiteralOrdinaryAbelianDetector.characterField_unramified_of_source_functions
    N B hNB α X H ℬ D ℓ P C.field hQ hHtwo hA hrational hℓtwo hH hℬ
    ρ hρ hinv hαρ (hSerre F) L r (hNavarro F r) S hS hlocalbase

end Feit.GlobalOrdinaryAbelianDetectorR2
