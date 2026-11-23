import Feit.IntegralFunctionBasisEmbedding
import Feit.E7RationalSeriesBasicSetR44

/-! The same central-trivial series basic set descends through the original
finite quotient. CE supplies the integral basis upstairs. Navarro 9.9(c)
supplies the actual ordinary/Brauer inflation correspondences for the same
block union, in one residue-root convention; it does not supply a basis
downstairs. Injective precomposition reflects that basis, and the retained
series-stability construction then builds BlockBasisAt. Prime-regular
surjectivity and the exact published correspondences remain precise inputs.
No conductor, extension, field or matched conclusion is a source premise. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OriginalQuotientBasicSetR50
open NumberField OrdinaryCharacterAction ResidueBrauerCharacter IntegralFunctionBasis
open E7RationalSeriesBasicSetR44 SourceCyclicConductorR2

private theorem range_equiv {I J M : Type*} (e : I ≃ J) (a : J → M) :
    Set.range (fun i => a (e i)) = Set.range a := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨e.symm j,congrArg a (e.apply_symm_apply j)⟩

/-- Exact inflation values and reindexing reflect the original integral basis. -/
theorem basis_of_inflation {X Y I J I0 J0 : Type*}
    (q : X → Y) (hq : Function.Surjective q)
    (a0 : I0 → X → ℂ) (b0 : J0 → X → ℂ)
    (a : I → Y → ℂ) (b : J → Y → ℂ)
    (eI : I ≃ I0) (eJ : J ≃ J0)
    (ha : ∀ i x, a0 (eI i) x = a i (q x))
    (hb : ∀ j x, b0 (eJ j) x = b j (q x))
    (hCE : IsBasisOfLattice a0 b0) : IsBasisOfLattice a b := by
  let L : (Y → ℂ) →ₗ[ℤ] (X → ℂ) :=
    { toFun := fun f x => f (q x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hL : Function.Injective L := by
    intro f g h
    funext y
    obtain ⟨x,rfl⟩ := hq y
    exact congrFun h x
  have hr : IsBasisOfLattice (fun i => a0 (eI i)) (fun j => b0 (eJ j)) := by
    refine ⟨hCE.1.comp eI eI.injective,?_⟩
    rw [range_equiv,range_equiv]
    exact hCE.2
  apply (isBasisOfLattice_map_iff L hL a b).mp
  have hA : (fun i => L (a i)) = (fun i => a0 (eI i)) := by
    funext i x
    exact (ha i x).symm
  have hB : (fun j => L (b j)) = (fun j => b0 (eJ j)) := by
    funext j x
    exact (hb j x).symm
  rw [hA,hB]
  exact hr

def primeRegularMap {G S : Type*} [Group G] [Group S] (pi : G →* S) (ell : ℕ) :
    PrimeRegularElement (G := G) ell → PrimeRegularElement (G := S) ell :=
  fun x => ⟨pi x.val,x.property.map pi⟩

/-- Precisely the source blocks meeting the same upstairs ordinary series. -/
def sourceBlocks {G : Type} [Group G] [Finite G] {ell : ℕ} [Fact ell.Prime]
    (C : GlobalBrauerResidueConvention ell)
    (F : IntermediateField ℚ ℂ) [NumberField F] (B0 : Set (Irr G)) :
    Set (ModularBlocks.Block C.field G) :=
  {b | ∃ chi ∈ B0, C.OrdinarySupportedAt F b chi}

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] {ell : ℕ} [Fact ell.Prime]
    (C : GlobalBrauerResidueConvention ell)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (pi : G →* N) (hpiRegular : Function.Surjective (primeRegularMap pi ell))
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

include hpiRegular hOrdinary hBrauer hCE in
theorem original_quotient_basic_set : CEBasis N C F B := by
  exact basis_of_inflation (primeRegularMap pi ell) hpiRegular _ _ _ _
    ordinaryInflation brauerInflation (fun i x => hOrdinary i x.val) hBrauer hCE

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
def original_quotient_block_basis : BlockBasisAt N H chi ell C := by
  have hbasis := original_quotient_basic_set N C F pi hpiRegular B0 B
    ordinaryInflation brauerInflation hOrdinary hBrauer hCE
  rw [hB] at hbasis
  exact blockBasisAt N series hpartition perm hperm s chi hchi C F H hinv hSerre hbasis

set_option pp.maxSteps 20000 in
#check original_quotient_basic_set
set_option pp.maxSteps 20000 in
#check original_quotient_block_basis
end Feit.E7OriginalQuotientBasicSetR50
