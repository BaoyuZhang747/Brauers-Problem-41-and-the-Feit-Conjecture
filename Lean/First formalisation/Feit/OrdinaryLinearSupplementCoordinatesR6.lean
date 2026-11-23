import Feit.SourceLinearSelectedSupplementR6
import Feit.OrdinarySelectorSupplementTransportR6

/-! The proved full GL supplements are transported to the exact canonical
SL coordinates of each original character and selector. The matrix square,
total restriction pairing and selected constituent are transported explicitly.
Only the original total multiplicity-one assertion remains OPEN. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.OrdinaryLinearSupplementCoordinatesR6
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open NilpotentJordanBasisInputR3 OrdinaryUniformRootCosetR6
open FiniteMatrixPrimaryOrbitsR3 SourcePacketCriterionR6
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2

private theorem simple_center_transport {A B : Type} [Group A] [Group B]
    (e : A ≃* B) [IsSimpleGroup (B ⧸ Subgroup.center B)] :
    IsSimpleGroup (A ⧸ Subgroup.center A) := by
  have hc : (Subgroup.center A).map e.toMonoidHom = Subgroup.center B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact MulEquivClass.apply_mem_center e hy
    · intro hx
      exact ⟨e.symm x, MulEquivClass.apply_mem_center e.symm hx, e.apply_symm_apply x⟩
  exact (QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e hc).isSimpleGroup

private theorem pairing_upper {A B : Type} [Group A] [Group B]
    [Finite A] [Finite B] (e : A ≃* B) (U : Subgroup A) (eta : Irr U) (f : B → ℂ) :
    characterInnerProduct (eta : U → ℂ) (fun u => f (e u.val)) =
      characterInnerProduct (OrdinarySelectorCoordinateTransportR6.eta e U eta :
        OrdinarySelectorCoordinateTransportR6.upper e U → ℂ) (fun u => f u.val) := by
  simpa only [OrdinarySelectorCoordinateTransportR6.eta_original,
    OrdinarySelectorCoordinateTransportR6.upperEquiv_val] using
    VirtualFiberProduct.pairing_comp_equiv
      (OrdinarySelectorCoordinateTransportR6.upperEquiv e U)
      (OrdinarySelectorCoordinateTransportR6.eta e U eta : _ → ℂ) (fun u => f u.val)

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

section Uniform
open OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open OrdinaryUniformSelectorCoordinatesR6
variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hn : 3 ≤ rank k a)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a)))]

local notation "len" => uniformLengths k a
local notation "eqv" => linearEquiv F k a
local notation "E" => StandardLinearInductionR3.ambientEquiv F len (rank k a) (sum_lengths_rank k a)
local notation "rho" => linearRho h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p psi
  (linearScalarLabel F L p psi k hkp lam a ha hstable)
local notation "SL" => Matrix.SpecialLinearGroup (Fin (rank k a)) F
local notation "U" => linearUpper F k a
local notation "eta" => linearEta F k a p
local notation "U0" => SourceLinearStaircaseIsotypicR3.upper F len
local notation "eta0" => SourceLinearStaircaseIsotypicR3.eta F len p

include hsep hKL hn in
theorem uniform_full_innerProduct (theta : Irr SL)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL ∘ (U).subtype) = 1)
    (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta rho)
    (hselect : characterInnerProduct (eta : U → ℂ)
      ((theta : _ → ℂ) ∘ (U).subtype) = 1) :
    InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta) := by
  let : Group.IsPerfect (Matrix.SpecialLinearGroup (Index len) F) :=
    Group.IsPerfect.ofSurjective (f := (eqv).symm.toMonoidHom) (eqv).symm.surjective
  let : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Index len)) :=
    simple_center_transport eqv
  have hsquare : ∀ x, E (Matrix.SpecialLinearGroup.toGL x) =
      Matrix.SpecialLinearGroup.toGL (eqv x) := fun x =>
    (StandardLinearCharacterCoordinatesR3.toGL_specialEquiv F len (rank k a) (sum_lengths_rank k a) x).symm
  have ht0 : characterInnerProduct (eta0 : U0 → ℂ)
      (fun u => rho (Matrix.SpecialLinearGroup.toGL (eqv u.val))) = 1 :=
    (pairing_upper eqv U0 eta0
      ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL)).trans htotal
  have ht : characterInnerProduct (eta0 : U0 → ℂ)
      ((VirtualFiberProduct.pullbackIrr E rho : _ → ℂ) ∘
        Matrix.SpecialLinearGroup.toGL ∘ (U0).subtype) = 1 := by
    have hf : ((VirtualFiberProduct.pullbackIrr E rho : _ → ℂ) ∘
        Matrix.SpecialLinearGroup.toGL ∘ (U0).subtype) =
        (fun u : U0 => rho (Matrix.SpecialLinearGroup.toGL (eqv u.val))) := by
      funext u
      exact (VirtualFiberProduct.pullbackIrr_apply E rho (Matrix.SpecialLinearGroup.toGL u.val)).trans
        (congrArg (fun x => rho x) (hsquare u.val))
    exact (congrArg (fun f : U0 → ℂ => characterInnerProduct (eta0 : U0 → ℂ) f) hf).trans ht0
  have hi := (OrdinaryConstituentCountTransportR6.liesAbove_of_square
    eqv E Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL hsquare theta rho).mpr hAbove
  have he : Irr.LiesAbove (U0).subtype eta0 (VirtualFiberProduct.pullbackIrr eqv theta) := by
    change characterInnerProduct (eta0 : U0 → ℂ)
      (fun u : U0 => VirtualFiberProduct.pullbackIrr eqv theta u.val) ≠ 0
    exact ((linear_restriction_pairing F k a p theta).trans hselect).trans_ne one_ne_zero
  have hp := SourceLinearSelectedSupplementR6.uniform_full_innerProduct
    h hbasis hJordan hGL hsep hKL F L p psi k hkp lam a ha hstable hn 
    (VirtualFiberProduct.pullbackIrr eqv theta) ht hi he
  exact OrdinarySelectorSupplementTransportR6.full_innerProduct_of_pullback
    eqv U0 eta0 (VirtualFiberProduct.pullbackIrr eqv theta) theta rfl hp
end Uniform

section Unequal
open FiniteSourceTwoColourTorusR6 OrdinaryUnequalLengthsR6 SourcePacketTwoColourR6
open OrdinaryUnequalSelectorCoordinatesR6
variable (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b)))]

local notation "len" => lengths k a b
local notation "eqv" => linearEquiv F k a b hab
local notation "E" => StandardLinearInductionR3.ambientEquiv F len (rank k a b) (sum_lengths_rank k a b hab.le)
local notation "rho" => linearRho h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p psi
  (linearScalarLabel F L p psi k h2kp lam a b ha hb hstable)
local notation "SL" => Matrix.SpecialLinearGroup (Fin (rank k a b)) F
local notation "U" => linearUpper F k a b hab
local notation "eta" => linearEta F k a b hab p
local notation "U0" => SourceLinearStaircaseIsotypicR3.upper F len
local notation "eta0" => SourceLinearStaircaseIsotypicR3.eta F len p

include hsep hKL  in
theorem unequal_full_innerProduct (theta : Irr SL)
    (htotal : characterInnerProduct (eta : U → ℂ)
      ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL ∘ (U).subtype) = 1)
    (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta rho)
    (hselect : characterInnerProduct (eta : U → ℂ)
      ((theta : _ → ℂ) ∘ (U).subtype) = 1) :
    InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta) := by
  let : Group.IsPerfect (Matrix.SpecialLinearGroup (Index len) F) :=
    Group.IsPerfect.ofSurjective (f := (eqv).symm.toMonoidHom) (eqv).symm.surjective
  let : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Index len)) :=
    simple_center_transport eqv
  have hsquare : ∀ x, E (Matrix.SpecialLinearGroup.toGL x) =
      Matrix.SpecialLinearGroup.toGL (eqv x) := fun x =>
    (StandardLinearCharacterCoordinatesR3.toGL_specialEquiv F len (rank k a b) (sum_lengths_rank k a b hab.le) x).symm
  have ht0 : characterInnerProduct (eta0 : U0 → ℂ)
      (fun u => rho (Matrix.SpecialLinearGroup.toGL (eqv u.val))) = 1 :=
    (pairing_upper eqv U0 eta0
      ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL)).trans htotal
  have ht : characterInnerProduct (eta0 : U0 → ℂ)
      ((VirtualFiberProduct.pullbackIrr E rho : _ → ℂ) ∘
        Matrix.SpecialLinearGroup.toGL ∘ (U0).subtype) = 1 := by
    have hf : ((VirtualFiberProduct.pullbackIrr E rho : _ → ℂ) ∘
        Matrix.SpecialLinearGroup.toGL ∘ (U0).subtype) =
        (fun u : U0 => rho (Matrix.SpecialLinearGroup.toGL (eqv u.val))) := by
      funext u
      exact (VirtualFiberProduct.pullbackIrr_apply E rho (Matrix.SpecialLinearGroup.toGL u.val)).trans
        (congrArg (fun x => rho x) (hsquare u.val))
    exact (congrArg (fun f : U0 → ℂ => characterInnerProduct (eta0 : U0 → ℂ) f) hf).trans ht0
  have hi := (OrdinaryConstituentCountTransportR6.liesAbove_of_square
    eqv E Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL hsquare theta rho).mpr hAbove
  have he : Irr.LiesAbove (U0).subtype eta0 (VirtualFiberProduct.pullbackIrr eqv theta) := by
    change characterInnerProduct (eta0 : U0 → ℂ)
      (fun u : U0 => VirtualFiberProduct.pullbackIrr eqv theta u.val) ≠ 0
    exact ((linear_restriction_pairing F k a b hab p theta).trans hselect).trans_ne one_ne_zero
  have hp := SourceLinearSelectedSupplementR6.unequal_full_innerProduct
    h hbasis hJordan hGL hsep hKL F L p psi k h2kp lam a b ha hb hab hstable 
    (VirtualFiberProduct.pullbackIrr eqv theta) ht hi he
  exact OrdinarySelectorSupplementTransportR6.full_innerProduct_of_pullback
    eqv U0 eta0 (VirtualFiberProduct.pullbackIrr eqv theta) theta rfl hp
end Unequal

end Feit.OrdinaryLinearSupplementCoordinatesR6
