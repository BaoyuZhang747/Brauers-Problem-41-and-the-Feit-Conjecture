import Feit.OrdinaryFieldMatchedPairR33
import Feit.F4OriginalCoxeterLowerR30
import Feit.FieldPrimeCyclicTwelveMatricesR32

/-! The original ordinary-field lower conclusion, retaining the actual
cyclic intersection of order twelve and its faithful degree-one character.
The upper character and its SAME alpha are internal Carter/HC dependencies.
The order-twelve element is derived from the cited subsystem maps, including
the F4 product below; it is never an additional cited input. -/
noncomputable section
namespace Feit.OrdinaryFieldOriginalLowerR33
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient FieldCyclicTwelveLowerR32
open scoped MatrixGroups

theorem f4_prime_order_twelve {k X : Type*} [Field k] [Group X]
    (sigma : X →* X) (hodd : (2 : k) ≠ 0)
    (e1 e2 : SL(2, k) →* fixed sigma 1)
    (he1 : Function.Injective e1) (he2 : Function.Injective e2)
    (hcomm : ∀ x y, Commute (e1 x) (e2 y)) :
    ∃ z : fixed sigma 1, orderOf z = 12 := by
  let x := e1 FieldPrimeCyclicTwelveMatricesR32.third
  let y := e2 FieldPrimeCyclicTwelveMatricesR32.quarter
  have hx : orderOf x = 3 := (orderOf_injective e1 he1 _).trans
    FieldPrimeCyclicTwelveMatricesR32.third_order
  have hy : orderOf y = 4 := (orderOf_injective e2 he2 _).trans
    (FieldPrimeCyclicTwelveMatricesR32.quarter_order hodd)
  refine ⟨x * y, ?_⟩
  rw [(hcomm _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]

def Conclusion {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hf : 0 < f)
    [Finite (fixed sigma f)] (chi : Irr (fixed sigma f)) : Prop :=
  ∃ H : Subgroup (Ambient (automorphism sigma f hf)),
    ∃ P : CyclotomicMatchedPairData (normal (automorphism sigma f hf)) H
      (chi.realization.pullbackOfEquiv (normalEquiv (automorphism sigma f hf)).symm)
      (conjugationImage (normal (automorphism sigma f hf))),
      Nat.card (normal (automorphism sigma f hf) ⊓ H : Subgroup (Ambient
        (automorphism sigma f hf))) = 12 ∧
      IsCyclic (normal (automorphism sigma f hf) ⊓ H : Subgroup (Ambient
        (automorphism sigma f hf))) ∧
      P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
      P.alpha.field = cyclotomicField 12

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem exists_original_lower_matched
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed (pointEnd L sigma) f)]
    (horder : orderOf (automorphism (pointEnd L sigma) f hf) = f)
    (hfaith : Function.Injective
      (CyclicLiftSourceTransportR14.action (automorphism (pointEnd L sigma) f hf)))
    (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = 12)
    (xi : ℂ) (hxi : xi ^ 12 = 1) (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = xi)
    (chi : Irr (fixed (pointEnd L sigma) f))
    (Z : Irr (Ambient (automorphism (pointEnd L sigma) f hf)))
    (hZn : ∀ g : fixed (pointEnd L sigma) f, Z (SemidirectProduct.inl g) = chi g)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) f hf)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma) f hf)),
      BrauerRealisationInput H)
    (hreturns : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 12) tau →
      ∃ ell : Ambient (automorphism (pointEnd L sigma) f hf) ⧸
          normal (automorphism (pointEnd L sigma) f hf) →* ℂˣ,
        Irr.galoisConjugate hBA tau Z = Z.twist
          (ell.comp (QuotientGroup.mk' (normal (automorphism (pointEnd L sigma) f hf)))) ∧
        (ell (CyclicAutomorphismAmbient.generator (automorphism (pointEnd L sigma) f hf)) : ℂ) =
          ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    Conclusion (pointEnd L sigma) f hf chi := by
  let s := pointEnd L sigma
  let L0 := primeCycle s z
  let hL0 := primeCycle_fixed s z
  have hcard : Nat.card L0 = 12 := primeCycle_card s z hz
  letI : Finite L0 := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  obtain ⟨lambda, hb, _, n, _, a, ha, _, Y, ⟨hY, hYalpha⟩, _⟩ :=
    exists_same_alpha s f hf horder
      (fun n => FiniteModelLangGeneralWitnessR11.exists_lang_witness
        (F := F) (L := L) (G := G) (sigma := sigma) hLang hDomain f hf n)
      z hz xi hxi alpha halpha
  let H := carrier s f hf L0 hL0 n a ha
  obtain ⟨P, hP⟩ := OrdinaryFieldMatchedPairR33.matched_of_same_upper
    s f hf L0 hL0 n a ha horder hfaith chi Z hZn lambda hb alpha Y hY hYalpha
    (by rw [hcard]; decide) hBA (hBH H)
    (fun tau hfix => hreturns tau (by simpa only [hcard] using hfix))
  let e := (intersectionEquiv s f hf L0 hL0 n a ha horder).trans
    (lowerEquiv s f hf L0 hL0 n a ha).symm
  refine ⟨H, P, (Nat.card_congr e.toEquiv).trans hcard, e.isCyclic.mpr inferInstance, ?_, ?_, ?_⟩
  · rw [hP]
    rfl
  · rw [hP]
    exact OrdinaryFieldMatchedPairR33.lowerCharacter_injective
      s f hf L0 hL0 n a ha horder lambda hb
  · rw [hP, lowerCharacter_field s f hf L0 hL0 n a ha horder lambda hb, hcard]

end Feit.OrdinaryFieldOriginalLowerR33
