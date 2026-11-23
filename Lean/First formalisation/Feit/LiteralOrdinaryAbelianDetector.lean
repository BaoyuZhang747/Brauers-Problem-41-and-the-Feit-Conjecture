import Feit.OrdinaryAbelianBasicSetUnramified
import Feit.LiteralOrdinaryCyclicDetector

/-! Literal ordinary-character and complex Brauer-function input for the
abelian two-group detector. The finite selected-character index and action,
coefficient-field equivariances, selected modular classes, fixed member and
actual ordinary restriction comparison are constructed. The prescribed X and
actual common coefficient field are fixed throughout. The middle ordinary
character is rational; its field unramifiedness is derived. The upper quotient
is merely abelian of two-power order. Published reduction inputs remain explicit.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.LiteralOrdinaryAbelianDetector

open NumberField NumberFieldModularSystem SimpleRepresentationClasses
open OrdinaryCharacterAction ResidueBrauerCharacter IntegralFunctionBasis

variable {A : Type} [Group A] [Finite A]
  (N B : Subgroup A) [N.Normal] [B.Normal] (hNB : N ≤ B)
  [IsMulCommutative (A ⧸ B)] [IsCyclic (B ⧸ N.subgroupOf B)]
  (α : Irr B) (X : CharacterExtensions B α)
  (H : Subgroup A) (ℬ : Set (Irr N))
  (D : CommonDetectorCoefficientField X.val (selectedCharacter (B := ℬ)))
  (ℓ : ℕ) [Fact ℓ.Prime]
  (P : Ideal (𝓞 D.normalFamily.field)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(ℓ : ℤ)})]
  (E : Type) [Field E] [IsAlgClosed E]
  [Algebra (residueField D.normalFamily.field P) E]
  [Algebra (localRing D.normalFamily.field P) E]
  [IsScalarTower (localRing D.normalFamily.field P)
    (residueField D.normalFamily.field P) E]

include hNB in
/-- A stable set of actual ordinary characters, with an actual integral basis
of complex Brauer functions and its invariant member rho, excludes inertia on
the same prescribed extension X. Only source-shaped ordinary/function data
are required; every generic detector indexing/coefficient adapter is derived. -/
theorem characterField_unramified_of_source_functions
    (hQ : IsPGroup 2 (A ⧸ B)) (hHtwo : IsPGroup 2 H)
    (hA : BrauerRealisationInput A)
    (hrational : α.field = ⊥) (hℓtwo : ℓ ≠ 2)
    (hH : Function.Surjective ((QuotientGroup.mk' B).comp H.subtype))
    (hℬ : IsStable ((MulAut.conjNormal : A →* MulAut N).comp H.subtype) ℬ)
    (ρ : Irr N) (hρ : ρ ∈ ℬ)
    (hinv : ∀ g : A, ∀ n : N, ρ (MulAut.conjNormal g n) = ρ n)
    (hαρ : ∀ n : N, α ⟨n.val, hNB n.property⟩ = ρ n)
    (hL : LatticeIndependenceInput
      (systemOfLiesOver D.normalFamily.field P (Fact.out : ℓ.Prime)))
    (L : StableIntegralLattice (localRing D.normalFamily.field P)
      D.ambientRepresentation)
    (r : CompatibleResidueRootLift (localRing D.normalFamily.field P) E
      (primeRegularExponent ℓ N)) :
    letI : CharP (residueField D.normalFamily.field P) ℓ :=
      characteristic_of_liesOver D.normalFamily.field P (Fact.out : ℓ.Prime)
    letI : CharP E ℓ :=
      charP_of_injective_algebraMap
        (algebraMap (residueField D.normalFamily.field P) E).injective ℓ
    ∀ (_htrace : StableReductionBrauerTraceInput (Fact.out : ℓ.Prime)
      (systemOfLiesOver D.normalFamily.field P (Fact.out : ℓ.Prime)) r)
    (S : Set (IrreducibleBrauerFunction (K := ℂ) (Fact.out : ℓ.Prime) r))
    (_hS : ∀ g : H, ∀ φ ∈ S, (MulAut.conjNormal (g : A) : MulAut N) • φ ∈ S)
    (_hbase : IsBasisOfLattice
      (fun i : Selected ℬ => fun n : PrimeRegularElement (G := N) ℓ =>
        selectedCharacter i n.val)
      (fun φ : S => φ.val.val)),
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  let : CharP (residueField D.normalFamily.field P) ℓ :=
    characteristic_of_liesOver D.normalFamily.field P (Fact.out : ℓ.Prime)
  let : CharP E ℓ := charP_of_injective_algebraMap
    (algebraMap (residueField D.normalFamily.field P) E).injective ℓ
  intro htrace S hS hbase
  let c : H →* MulAut N := (MulAut.conjNormal : A →* MulAut N).comp H.subtype
  let := selectedAction c ℬ hℬ
  let m : Selected ℬ → Type := fun i => Fin (selectedCharacter i).realization.degree
  have e : ∀ g : H, ∀ i : Selected ℬ, Representation.Equiv
      (pull (MulAut.conjNormal (g : A)) (D.normalFamily.representation i))
      (D.normalFamily.representation (g • i)) := by
    intro g i
    exact D.normalFamily.pullEquiv (c g) i (g • i)
      (fun n => (selectedCharacter_smul_apply c ℬ hℬ g i n).symm)
  have hdata := ResidueBrauerBasicSet.basicSet_and_stable_of_source_functions
    (fun i => m i → D.normalFamily.field) D.normalFamily.representation
    (Fact.out : ℓ.Prime) r S (fun i => (selectedCharacter i : N → ℂ))
    (fun i n => D.normalFamily.affords i n) c hS hbase
  let i : Selected ℬ := selectedElement ℬ ρ hρ
  have hi : ∀ g : H, g • i = i :=
    selectedElement_fixed_of_invariant c ℬ hℬ ρ hρ (fun g n => hinv (g : A) n)
  have hX : ∀ n : N, X.val n = ρ.realization.character n := by
    intro n
    exact (X.property ⟨n.val, hNB n.property⟩).trans
      ((hαρ n).trans (congrFun ρ.realization_character n).symm)
  let : Algebra (residueField D.ambientRealisation.field P) E :=
    inferInstanceAs (Algebra (residueField D.normalFamily.field P) E)
  let : Algebra (localRing D.ambientRealisation.field P) E :=
    inferInstanceAs (Algebra (localRing D.normalFamily.field P) E)
  let : IsScalarTower (localRing D.ambientRealisation.field P)
      (residueField D.ambientRealisation.field P) E :=
    inferInstanceAs (IsScalarTower (localRing D.normalFamily.field P)
      (residueField D.normalFamily.field P) E)
  let : CharP (residueField D.ambientRealisation.field P) ℓ :=
    inferInstanceAs (CharP (residueField D.normalFamily.field P) ℓ)
  exact OrdinaryAbelianBasicSetUnramified.characterField_unramified_of_rational
    N B hNB α X D.ambientRealisation ℓ P E hA hrational hQ hℓtwo hL L
    H.subtype hHtwo hH
    m D.normalFamily.representation r htrace e (classesOf (Fact.out : ℓ.Prime) r S)
    hdata.2 hdata.1 i hi ρ.realization (D.normalFamily.equivalence i) hX

end Feit.LiteralOrdinaryAbelianDetector
