import Feit.G2CharacteristicThreeUnipotentR43

/-! Exact raw flag/cohomology/modular inputs for the retained ten-character
G2(3^f) construction. Membership in the six-plus-three-plus-one classification
is separate; no branch relation or family source conclusion is a field. -/
noncomputable section
set_option Elab.async false
namespace Feit.G2CharacteristicThreeOriginalInputsR54
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient
universe u

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed (pointEnd L sigma) (2 * f))]

local notation "S" => fixed (pointEnd L sigma) (2 * f)
local notation "hperiod" => Nat.mul_pos (by decide : 0 < 2) hf

structure Data where
  lang : FiniteModelSteinbergGeneralR11.LangStatement
  finiteFixed : FiniteModelSteinbergGeneralR11.FiniteFixedStatement
  domain : FiniteModelSteinbergR11.Domain F L G sigma
  primitive : fixed (pointEnd L sigma) 1 ≃* MulAut G2ProjectiveSixModelR26.PSL
  flag : FlagGeometry (pointEnd L sigma) f hperiod
  q_gt_one : 1 < (3 : ℚ) ^ f
  automorphisms : AutomorphismRecognition (pointEnd L sigma) f hperiod
  primitiveFlag : PrimitiveRecognition (pointEnd L sigma) f hperiod flag q_gt_one
  group_order : Nat.card S = (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)
  Borels : Type
  gallery : G2CoxeterOriginalGalleryR29.Geometry (B := Borels) (pointEnd L sigma) f hperiod
  xi : Fin 3 → (cyclotomicField 3)ˣ
  xi_values : ∀ j, ((xi j : cyclotomicField 3) : ℂ) = -1 ∨
    ((xi j : cyclotomicField 3) : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) ∨
    ((xi j : cyclotomicField 3) : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 2
  coxeter : Fin 3 → Irr S
  coxeter_fields : ∀ j, (coxeter j).field ≤ cyclotomicField 3
  coxeter_cohomology : ∀ j,
    G2OriginalCoxeterConclusionR29.UniformCohomologyInput.{u} gallery (xi j) (coxeter j)
  plus : Irr S
  plus_rational : plus.field = ⊥
  plus_invariant : ∀ g, plus (automorphism (pointEnd L sigma) (2 * f) hperiod g) = plus g
  plus_odd : G2PlusOddExceptionalInputR29.Input (pointEnd L sigma) f hperiod plus
  principal_extension : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
    DudasMallePrincipalExtensionInputR30.Input C
  stable_lattice : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
    C.SerreLatticeIndependenceInput
  plus_block : Even f →
    G2PlusPrincipalBlockAvailabilityInputR30.Input (pointEnd L sigma) f hperiod plus
  ree_orders : ∀ b : ℕ, 0 < b → Odd b → b ∣ 2 * f →
    Nat.card (fixed (pointEnd L sigma) b) = (3 ^ b) ^ 3 * (3 ^ b - 1) * ((3 ^ b) ^ 3 + 1)
  brauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T

/-- Literal classification membership, independent of the desired relation. -/
def Member (D : Data.{u} F L G sigma f hf) (chi : Irr S) : Prop :=
  Principal (pointEnd L sigma) f hperiod D.flag chi ∨
    (∃ j : Fin 3, chi = D.coxeter j) ∨ chi = D.plus

/-- Construct the relation on this exact character and its full stabilizer. -/
theorem relation (D : Data.{u} F L G sigma f hf) (chi : Irr S)
    (hchi : Member F L G sigma f hf D chi) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi)) := by
  exact G2CharacteristicThreeUnipotentR43.original_unipotent_relation
    F L G sigma D.lang D.finiteFixed D.domain D.primitive f hf D.flag
    D.q_gt_one D.automorphisms D.primitiveFlag D.group_order D.Borels D.gallery
    D.xi D.xi_values D.coxeter D.coxeter_fields D.coxeter_cohomology
    D.plus D.plus_rational D.plus_invariant D.plus_odd D.principal_extension
    D.stable_lattice D.plus_block D.ree_orders D.brauer chi hchi

end Feit.G2CharacteristicThreeOriginalInputsR54
