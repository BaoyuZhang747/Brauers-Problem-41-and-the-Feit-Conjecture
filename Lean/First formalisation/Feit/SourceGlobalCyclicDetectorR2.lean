import Feit.GlobalCyclicBlockDetectorR2

/-! Pointwise source forms of the fixed-global cyclic detector. The dyadic
form accepts m odd and ell an odd prime; the two-prime form accepts (m,6)=1
and ell>=5. All coprimality conditions are derived. The actual global block
union and its single ordinary basic set precede the same arbitrary X. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceGlobalCyclicDetectorR2

open NumberField OrdinaryCharacterAction ResidueBrauerCharacter IntegralFunctionBasis
open CyclicSemidirectDetectorGeometry

variable {A : Type} [Group A] [Finite A]

theorem dyadic_characterField_unramified
    (N : Subgroup A) [N.Normal] (φ : A)
    (hsplit : N.IsComplement' (Subgroup.zpowers φ))
    (a m : ℕ) (ho : orderOf φ = 2 ^ a * m) (hm : Odd m)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (C : GlobalBrauerResidueConvention ℓ)
    (hL : C.SerreLatticeIndependenceInput)
    (htrace : C.NavarroStableTraceInput N) :
    let B := overgroup N φ (2 ^ a)
    let H := complement φ m
    letI := overgroup_normal N φ hsplit (2 ^ a)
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
  have ho' : orderOf φ = (2 ^ a * 3 ^ 0) * m := by simpa using ho
  have hm' : (2 ^ a * 3 ^ 0).Coprime m := by
    simpa using SourceCyclicIntegralDetector.dyadic_coprime (a := a) hm
  have hℓ' : ℓ.Coprime (2 ^ a * 3 ^ 0) := by
    simpa using SourceCyclicIntegralDetector.odd_prime_coprime_dyadic
      (Fact.out : ℓ.Prime) hℓ a
  let T (F : ℕ) : Prop :=
    let B := overgroup N φ F
    let H := complement φ m
    letI := overgroup_normal N φ hsplit F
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
      (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1
  have h : T (2 ^ a * 3 ^ 0) :=
    GlobalCyclicBlockDetectorR2.characterField_unramified N φ hsplit a 0 m
      ho' hm' ℓ hℓ' hA hN C hL htrace
  exact Eq.mp (congrArg T (show 2 ^ a * 3 ^ 0 = 2 ^ a by simp)) h

theorem two_prime_characterField_unramified
    (N : Subgroup A) [N.Normal] (φ : A)
    (hsplit : N.IsComplement' (Subgroup.zpowers φ))
    (a b m : ℕ) (ho : orderOf φ = (2 ^ a * 3 ^ b) * m) (hm : m.Coprime 6)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ)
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
  exact GlobalCyclicBlockDetectorR2.characterField_unramified N φ hsplit a b m ho
    (SourceCyclicIntegralDetector.two_prime_coprime hm) ℓ
    (CyclotomicPrimeLayer.two_three_power_coprime (Fact.out : ℓ.Prime) hℓ a b).symm
    hA hN C hL htrace

end Feit.SourceGlobalCyclicDetectorR2
