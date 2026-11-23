import Feit.SourceGlobalCyclicDetectorR2
import Feit.LowerFieldUnramifiedR2
import Feit.QuadraticBaseExtensionConductor
import Feit.TwoPrimeExtensionConductor

/-! The fixed-global source detector gives conductor bounds for the same X.

`quadratic_field_and_conductor` proves the conclusion of
`cla:quadratic-extension-field`, with the harmless stronger allowance that r
is any positive integer. Its stated odd squarefree r is a specialization.
The 24 and 24p endpoints prove only the arithmetic paragraph of
`exc:e7-two-prime-carrier`; no E7 realization or matched pair is claimed.

One global residue convention is fixed for each prime. The source supplies
an actual stable ordinary basic set and an actual stable block union at each
relevant prime, independently of X. No basis over arbitrary local systems,
upper-field unramifiedness, or desired conductor bound is an input.
The two reviewed published reduction propositions remain explicit.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceCyclicConductorR2

open NumberField OrdinaryCharacterAction ResidueBrauerCharacter IntegralFunctionBasis
open CyclicSemidirectDetectorGeometry
open scoped IsMulCommutative

variable {A : Type} [Group A] [Finite A]

/-- Only literal source basic-set data, for one chosen global convention.
This record contains no extension, coefficient, inertia, or field conclusion. -/
structure BlockBasisAt (N : Subgroup A) [N.Normal] (H : Subgroup A)
    (ρ : Irr N) (ℓ : ℕ) [Fact ℓ.Prime] (C : GlobalBrauerResidueConvention ℓ) where
  ordinary : Set (Irr N)
  blocks : Set (ModularBlocks.Block C.field N)
  ordinary_stable : IsStable ((MulAut.conjNormal : A →* MulAut N).comp H.subtype) ordinary
  blocks_stable : ∀ g : H, ∀ e ∈ blocks,
    ModularBlocks.mapBlock (MulAut.conjNormal (g : A)) e ∈ blocks
  basis : IsBasisOfLattice
    (fun i : Selected ordinary => fun n : PrimeRegularElement (G := N) ℓ =>
      selectedCharacter i n.val)
    (fun ψ : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ℓ.Prime)
      (C.primeRegularRootLift N) blocks => ψ.val.val)
  contains : ρ ∈ ordinary

/-- Source quadratic corollary for every prescribed extension of alpha.
The source's odd/squarefree conditions on r may be imposed, but are not needed
by the proved stronger positive-r field and conductor statement. -/
theorem quadratic_field_and_conductor
    (N : Subgroup A) [N.Normal] (φ : A)
    (hsplit : N.IsComplement' (Subgroup.zpowers φ))
    (a m : ℕ) (ho : orderOf φ = 2 ^ a * m) (hm : Odd m)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (ρ : Irr N) (hinv : ∀ g : A, ∀ n : N, ρ (MulAut.conjNormal g n) = ρ n)
    (hquadratic : Module.finrank ℚ ρ.field ≤ 2)
    (r : ℕ) (hr : 0 < r)
    (hbaseSupport : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ∣ r →
      (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 ρ.field) = 1)
    (C : ∀ ℓ : ℕ, ℓ.Prime → GlobalBrauerResidueConvention ℓ)
    (hpublished : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ 2 → ¬ ℓ ∣ r →
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).SerreLatticeIndependenceInput ∧ (C ℓ hℓ).NavarroStableTraceInput N)
    (hsets : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ 2 → ¬ ℓ ∣ r →
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      Nonempty (BlockBasisAt N (complement φ m) ρ ℓ (C ℓ hℓ))) :
    let B := overgroup N φ (2 ^ a)
    letI := overgroup_normal N φ hsplit (2 ^ a)
    ∀ (α : Irr B)
      (_hαρ : ∀ n : N, α ⟨n.val, (show N ≤ B from le_sup_left) n.property⟩ = ρ n)
      (_hfields : α.field = ρ.field) (X : CharacterExtensions B α),
      X.val.field ≤ cyclotomicField (8 * 2 ^ a * r) ∧
        X.val.conductor ∣ 8 * 2 ^ a * r := by
  dsimp only
  let B := overgroup N φ (2 ^ a)
  let H := complement φ m
  let := overgroup_normal N φ hsplit (2 ^ a)
  intro α hαρ hfields X
  have hcop := SourceCyclicIntegralDetector.dyadic_coprime (a := a) hm
  have hcomp : B.IsComplement' H :=
    SourceCyclicDetectorGroups.overgroup_complement N φ hsplit ho hcop
  let : IsCyclic H := inferInstanceAs (IsCyclic (Subgroup.zpowers (φ ^ m)))
  let : IsCyclic (A ⧸ B) := isCyclic_of_surjective
    (ComplementQuotientLines.quotientEquiv B H hcomp).toMonoidHom
    (ComplementQuotientLines.quotientEquiv B H hcomp).surjective
  have hcard : Nat.card (A ⧸ B) = 2 ^ a :=
    SourceCyclicDetectorGroups.quotient_card N φ hsplit ho hcop
  have hQ : IsPGroup 2 (A ⧸ B) := IsPGroup.of_card hcard
  have he : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ∣ r →
      (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
    intro ℓ hℓ h2 hnr
    let : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨D⟩ := hsets ℓ hℓ h2 hnr
    have hpub := hpublished ℓ hℓ h2 hnr
    have heα : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 α.field) = 1 := by
      rw [hfields]
      exact hbaseSupport ℓ hℓ h2 hnr
    exact SourceGlobalCyclicDetectorR2.dyadic_characterField_unramified
      N φ hsplit a m ho hm ℓ h2 hA hN (C ℓ hℓ) hpub.1 hpub.2
      D.ordinary D.blocks D.ordinary_stable D.blocks_stable D.basis
      ρ D.contains hinv α hαρ heα X
  have hαquad : Module.finrank ℚ α.field ≤ 2 := by rwa [hfields]
  simpa only [hcard] using
    QuadraticBaseExtensionConductor.field_and_conductor B α X hαquad hA hQ hr he

/-- The l=24 case of the source two-prime conductor paragraph (in particular
the carrier's p=3 branch). This is an abstract character-field statement and
does not construct an E7 group or matched pair. -/
theorem two_prime_twentyFour_field_and_conductor
    (N : Subgroup A) [N.Normal] (φ : A)
    (hsplit : N.IsComplement' (Subgroup.zpowers φ))
    (a b m : ℕ) (ho : orderOf φ = (2 ^ a * 3 ^ b) * m) (hm : m.Coprime 6)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (ρ : Irr N) (hinv : ∀ g : A, ∀ n : N, ρ (MulAut.conjNormal g n) = ρ n)
    (hρfield : ρ.field ≤ cyclotomicField 24)
    (C : ∀ ℓ : ℕ, ℓ.Prime → GlobalBrauerResidueConvention ℓ)
    (hpublished : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), 5 ≤ ℓ →
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).SerreLatticeIndependenceInput ∧ (C ℓ hℓ).NavarroStableTraceInput N)
    (hsets : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), 5 ≤ ℓ →
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      Nonempty (BlockBasisAt N (complement φ m) ρ ℓ (C ℓ hℓ))) :
    let B := overgroup N φ (2 ^ a * 3 ^ b)
    letI := overgroup_normal N φ hsplit (2 ^ a * 3 ^ b)
    ∀ (α : Irr B)
      (_hαρ : ∀ n : N, α ⟨n.val, (show N ≤ B from le_sup_left) n.property⟩ = ρ n)
      (_hfields : α.field = ρ.field) (X : CharacterExtensions B α),
      X.val.field ≤ cyclotomicField (24 * (2 ^ a * 3 ^ b)) ∧
        X.val.conductor ∣ 24 * (2 ^ a * 3 ^ b) := by
  dsimp only
  let B := overgroup N φ (2 ^ a * 3 ^ b)
  let H := complement φ m
  let := overgroup_normal N φ hsplit (2 ^ a * 3 ^ b)
  intro α hαρ hfields X
  have hcop := SourceCyclicIntegralDetector.two_prime_coprime (a := a) (b := b) hm
  have hcomp : B.IsComplement' H :=
    SourceCyclicDetectorGroups.overgroup_complement N φ hsplit ho hcop
  let : IsCyclic H := inferInstanceAs (IsCyclic (Subgroup.zpowers (φ ^ m)))
  let : IsCyclic (A ⧸ B) := isCyclic_of_surjective
    (ComplementQuotientLines.quotientEquiv B H hcomp).toMonoidHom
    (ComplementQuotientLines.quotientEquiv B H hcomp).surjective
  have hcard : Nat.card (A ⧸ B) = 2 ^ a * 3 ^ b :=
    SourceCyclicDetectorGroups.quotient_card N φ hsplit ho hcop
  have hαfield : α.field ≤ cyclotomicField 24 := by rwa [hfields]
  have he : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ →
      (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
    intro ℓ hℓ h5
    let : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨D⟩ := hsets ℓ hℓ h5
    have hpub := hpublished ℓ hℓ h5
    have heα := LowerFieldUnramifiedR2.of_le_twentyFour_of_five_le α.field hαfield ℓ hℓ h5
    exact SourceGlobalCyclicDetectorR2.two_prime_characterField_unramified
      N φ hsplit a b m ho hm ℓ h5 hA hN (C ℓ hℓ) hpub.1 hpub.2
      D.ordinary D.blocks D.ordinary_stable D.blocks_stable D.basis
      ρ D.contains hinv α hαρ heα X
  simpa only [Nat.mul_assoc] using
    TwoPrimeExtensionConductor.base_twentyFour B α X hA hαfield hcard he

/-- The l=24p, p>=5 arithmetic paragraph of the source two-prime carrier.
Its relative-degree and higher-prime-layer arguments come from the checked
same-extension conductor endpoint; no relative degree is assumed here. -/
theorem two_prime_twentyFour_prime_field_and_conductor
    (N : Subgroup A) [N.Normal] (φ : A)
    (hsplit : N.IsComplement' (Subgroup.zpowers φ))
    (a b m : ℕ) (ho : orderOf φ = (2 ^ a * 3 ^ b) * m) (hm : m.Coprime 6)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (ρ : Irr N) (hinv : ∀ g : A, ∀ n : N, ρ (MulAut.conjNormal g n) = ρ n)
    (hρfield : ρ.field ≤ cyclotomicField (24 * p))
    (C : ∀ ℓ : ℕ, ℓ.Prime → GlobalBrauerResidueConvention ℓ)
    (hpublished : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), 5 ≤ ℓ → ℓ ≠ p →
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      (C ℓ hℓ).SerreLatticeIndependenceInput ∧ (C ℓ hℓ).NavarroStableTraceInput N)
    (hsets : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), 5 ≤ ℓ → ℓ ≠ p →
      letI : Fact ℓ.Prime := ⟨hℓ⟩
      Nonempty (BlockBasisAt N (complement φ m) ρ ℓ (C ℓ hℓ))) :
    let B := overgroup N φ (2 ^ a * 3 ^ b)
    letI := overgroup_normal N φ hsplit (2 ^ a * 3 ^ b)
    ∀ (α : Irr B)
      (_hαρ : ∀ n : N, α ⟨n.val, (show N ≤ B from le_sup_left) n.property⟩ = ρ n)
      (_hfields : α.field = ρ.field) (X : CharacterExtensions B α),
      X.val.field ≤ cyclotomicField (24 * p * (2 ^ a * 3 ^ b)) ∧
        X.val.conductor ∣ 24 * p * (2 ^ a * 3 ^ b) := by
  dsimp only
  let B := overgroup N φ (2 ^ a * 3 ^ b)
  let H := complement φ m
  let := overgroup_normal N φ hsplit (2 ^ a * 3 ^ b)
  intro α hαρ hfields X
  have hcop := SourceCyclicIntegralDetector.two_prime_coprime (a := a) (b := b) hm
  have hcomp : B.IsComplement' H :=
    SourceCyclicDetectorGroups.overgroup_complement N φ hsplit ho hcop
  let : IsCyclic H := inferInstanceAs (IsCyclic (Subgroup.zpowers (φ ^ m)))
  let : IsCyclic (A ⧸ B) := isCyclic_of_surjective
    (ComplementQuotientLines.quotientEquiv B H hcomp).toMonoidHom
    (ComplementQuotientLines.quotientEquiv B H hcomp).surjective
  have hcard : Nat.card (A ⧸ B) = 2 ^ a * 3 ^ b :=
    SourceCyclicDetectorGroups.quotient_card N φ hsplit ho hcop
  have hαfield : α.field ≤ cyclotomicField (24 * p) := by rwa [hfields]
  have he : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ≠ p →
      (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
    intro ℓ hℓ h5 hℓp
    let : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨D⟩ := hsets ℓ hℓ h5 hℓp
    have hpub := hpublished ℓ hℓ h5 hℓp
    have heα := LowerFieldUnramifiedR2.of_le_twentyFour_mul_prime_of_five_le
      α.field hp hαfield ℓ hℓ h5 hℓp
    exact SourceGlobalCyclicDetectorR2.two_prime_characterField_unramified
      N φ hsplit a b m ho hm ℓ h5 hA hN (C ℓ hℓ) hpub.1 hpub.2
      D.ordinary D.blocks D.ordinary_stable D.blocks_stable D.basis
      ρ D.contains hinv α hαρ heα X
  simpa only [Nat.mul_assoc] using
    TwoPrimeExtensionConductor.base_twentyFour_prime B α X hA hp hp5 hαfield hcard he

/-- The radical in the last sentence of the quadratic source corollary is
the product of the distinct prime factors. Its modulus divides 24*F*p,
including p=3, without any exceptional-prime assumption. -/
theorem radical_three_prime_modulus_dvd (a p : ℕ) :
    8 * 2 ^ a * (∏ q ∈ (3 * p).primeFactors, q) ∣ 24 * 2 ^ a * p := by
  have hd := Nat.mul_dvd_mul (dvd_refl (8 * 2 ^ a)) (Nat.prod_primeFactors_dvd (3 * p))
  simpa only [show 8 * 2 ^ a * (3 * p) = 24 * 2 ^ a * p by ring] using hd

end Feit.SourceCyclicConductorR2
