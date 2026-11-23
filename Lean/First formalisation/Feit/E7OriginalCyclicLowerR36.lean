import Feit.E7CyclicTwentyFourLineR36
import Feit.E7PrimeCyclicTwentyFourMatricesR36
import Feit.OrdinaryFieldOriginalLowerR33

/-! Literal deleted-node-three A1 x A5 application for E7 in characteristic2.
The original injective product map lands in the F2-fixed points. Matrix orders,
the prescribed C24 line, the six actual n choices and the period-f Lang carrier
are deductions. The same alpha is used by the internal upper/lower join. -/
noncomputable section
namespace Feit.E7OriginalCyclicLowerR36
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open FieldCyclicTwelveLowerR32 E7CyclicTwentyFourLineR36
open scoped MatrixGroups IsMulCommutative

abbrev primeGenerator {X : Type*} [Group X] (sigma : X →* X)
    (e : SL(2, ZMod 2) × SL(6, ZMod 2) →* fixed sigma 1) : fixed sigma 1 :=
  e (FieldPrimeCyclicTwelveMatricesR32.third, 1) *
    e (1, E7PrimeCyclicTwentyFourMatricesR36.eighth)

abbrev primeLower {X : Type*} [Group X] (sigma : X →* X)
    (e : SL(2, ZMod 2) × SL(6, ZMod 2) →* fixed sigma 1) : Subgroup X :=
  primeCycle sigma (primeGenerator sigma e)

/-- The original product embedding supplies the literal C24 subgroup and
prescribed line, including the same six elements of the manuscript table. -/
theorem original_prime_line {X : Type*} [Group X] (sigma : X →* X)
    (e : SL(2, ZMod 2) × SL(6, ZMod 2) →* fixed sigma 1)
    (he : Function.Injective e) :
    Nat.card (primeLower sigma e) = 24 ∧
    ∃ Z U : primeLower sigma e,
      (Z : X) = (e (FieldPrimeCyclicTwelveMatricesR32.third, 1) : X) ∧
      (U : X) = (e (1, E7PrimeCyclicTwentyFourMatricesR36.eighth) : X) ∧
    ∃ lambda : primeLower sigma e →* ℂˣ,
      Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField 24 ∧
      lambda Z = CyclicComplexPairingR3.complexRoot 3 ∧
      lambda U = CyclicComplexPairingR3.complexRoot 8 ∧
      lambda (Z * U) = CyclicComplexPairingR3.complexRoot 24 ^ 11 ∧
      ∀ i : Fin 6, (lambda (selectedElement Z U i) : ℂ) = phase i := by
  let e3 : SL(2, ZMod 2) →* fixed sigma 1 :=
    { toFun := fun a => e (a, 1)
      map_one' := e.map_one
      map_mul' := by intro a b; simpa using e.map_mul (a, 1) (b, 1) }
  let e8 : SL(6, ZMod 2) →* fixed sigma 1 :=
    { toFun := fun a => e (1, a)
      map_one' := e.map_one
      map_mul' := by intro a b; simpa using e.map_mul (1, a) (1, b) }
  have he3 : Function.Injective e3 := by
    intro a b h
    exact congrArg Prod.fst (he h)
  have he8 : Function.Injective e8 := by
    intro a b h
    exact congrArg Prod.snd (he h)
  let z := e3 FieldPrimeCyclicTwelveMatricesR32.third
  let u := e8 E7PrimeCyclicTwentyFourMatricesR36.eighth
  have hz : orderOf (z : X) = 3 := (Subgroup.orderOf_coe z).trans
    ((orderOf_injective e3 he3 _).trans
      (FieldPrimeCyclicTwelveMatricesR32.third_order (k := ZMod 2)))
  have hu : orderOf (u : X) = 8 := (Subgroup.orderOf_coe u).trans
    ((orderOf_injective e8 he8 _).trans E7PrimeCyclicTwentyFourMatricesR36.eighth_order)
  have hc : Commute z u := by
    change e (FieldPrimeCyclicTwelveMatricesR32.third, 1) *
      e (1, E7PrimeCyclicTwentyFourMatricesR36.eighth) =
        e (1, E7PrimeCyclicTwentyFourMatricesR36.eighth) *
          e (FieldPrimeCyclicTwelveMatricesR32.third, 1)
    rw [← map_mul, ← map_mul]
    simp
  have hcX : Commute (z : X) (u : X) :=
    congrArg (fun t : fixed sigma 1 => (t : X)) hc
  exact exists_prescribed_line (z : X) (u : X) hz hu hcX

def Conclusion {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hf : 0 < f)
    [Finite (fixed sigma f)] (chi : Irr (fixed sigma f)) : Prop :=
  ∃ H : Subgroup (Ambient (automorphism sigma f hf)),
    ∃ P : CyclotomicMatchedPairData (normal (automorphism sigma f hf)) H
      (chi.realization.pullbackOfEquiv (normalEquiv (automorphism sigma f hf)).symm)
      (conjugationImage (normal (automorphism sigma f hf))),
      Nat.card (normal (automorphism sigma f hf) ⊓ H : Subgroup (Ambient
        (automorphism sigma f hf))) = 24 ∧
      IsCyclic (normal (automorphism sigma f hf) ⊓ H : Subgroup (Ambient
        (automorphism sigma f hf))) ∧
      P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
      P.alpha.field = cyclotomicField 24

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Apply general Lang to the same literal table element and the same alpha
used by the upper extension. The upper return is an internal proved dependency,
discharged by the toral or half-integral original caller, not a cited input. -/
theorem exists_original_lower_matched
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed (pointEnd L sigma) f)]
    (horder : orderOf (automorphism (pointEnd L sigma) f hf) = f)
    (hfaith : Function.Injective
      (CyclicLiftSourceTransportR14.action (automorphism (pointEnd L sigma) f hf)))
    (embedding : SL(2, ZMod 2) × SL(6, ZMod 2) →* fixed (pointEnd L sigma) 1)
    (hembedding : Function.Injective embedding)
    (i : Fin 6) (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = phase i)
    (chi : Irr (fixed (pointEnd L sigma) f))
    (Z : Irr (Ambient (automorphism (pointEnd L sigma) f hf)))
    (hZn : ∀ g : fixed (pointEnd L sigma) f, Z (SemidirectProduct.inl g) = chi g)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) f hf)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma) f hf)),
      BrauerRealisationInput H)
    (hreturns : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 24) tau →
      ∃ ell : Ambient (automorphism (pointEnd L sigma) f hf) ⧸
          normal (automorphism (pointEnd L sigma) f hf) →* ℂˣ,
        Irr.galoisConjugate hBA tau Z = Z.twist
          (ell.comp (QuotientGroup.mk' (normal (automorphism (pointEnd L sigma) f hf)))) ∧
        (ell (CyclicAutomorphismAmbient.generator (automorphism (pointEnd L sigma) f hf)) : ℂ) =
          ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    Conclusion (pointEnd L sigma) f hf chi := by
  let s := pointEnd L sigma
  let L0 := primeLower s embedding
  let hL0 := primeCycle_fixed s (primeGenerator s embedding)
  obtain ⟨hcard, z, u, hz, hu, lambda, hb, hfield, h3, h8, h24, htable⟩ :=
    original_prime_line s embedding hembedding
  letI : Finite L0 := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let n : L0 := selectedElement z u i
  have hn : (lambda n : ℂ) = phase i := htable i
  obtain ⟨a, ha⟩ := FiniteModelLangGeneralWitnessR11.exists_lang_witness
    (F := F) (L := L) (G := G) (sigma := sigma) hLang hDomain f hf (n : base L ⟶ G.X)
  obtain ⟨Y, hY, _⟩ := (LangCarrierSourceR11.source_carrier
    s f hf L0 hL0 n a ha horder lambda ((alpha : cyclotomicClosure) : ℂ)
    (halpha.trans hn.symm)).2
  let H := FieldCyclicTwelveLowerR32.carrier s f hf L0 hL0 n a ha
  obtain ⟨P, hP⟩ := OrdinaryFieldMatchedPairR33.matched_of_same_upper
    s f hf L0 hL0 n a ha horder hfaith chi Z hZn lambda hb alpha Y hY.1 hY.2
    (by rw [hcard]; decide) hBA (hBH H)
    (fun tau hfix => hreturns tau (by simpa only [show Nat.card L0 = 24 from hcard] using hfix))
  let e := (intersectionEquiv s f hf L0 hL0 n a ha horder).trans
    (lowerEquiv s f hf L0 hL0 n a ha).symm
  refine ⟨H, P, (Nat.card_congr e.toEquiv).trans hcard, e.isCyclic.mpr inferInstance, ?_, ?_, ?_⟩
  · rw [hP]
    rfl
  · rw [hP]
    exact OrdinaryFieldMatchedPairR33.lowerCharacter_injective
      s f hf L0 hL0 n a ha horder lambda hb
  · rw [hP, lowerCharacter_field s f hf L0 hL0 n a ha horder lambda hb, hcard]

end Feit.E7OriginalCyclicLowerR36
