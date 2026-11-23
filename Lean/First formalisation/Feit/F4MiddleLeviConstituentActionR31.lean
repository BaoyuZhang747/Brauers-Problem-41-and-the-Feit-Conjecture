import Feit.F4MiddleLeviHeckeEquivarianceR30
import Feit.B2ConstituentCharacterSwapR31
import Feit.CoinducedSupportedExtensionR16

/-! The original five middle-Levi constituents, their actual exceptional
automorphism action, and literal induction occurrence. Every character is
constructed from the same primitive range and full Hecke comparison. -/
noncomputable section
open scoped TensorProduct
namespace Feit.F4MiddleLeviConstituentActionR31
open Representation CoxeterHeckePresentationR2
open F4MiddleLeviHeckeEquivarianceR30 B2ConstituentEnumerationR31

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientSupportSpaceR16
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) [hirr : IsIrreducible rho]
  (a : MulAut G)
  (hP : (C.parabolic b J).map a.toMonoidHom = C.parabolic b J)
  (T : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
  (hT : ∀ (x : C.parabolic b J) (v : Fin d → ℂ),
    T (standardInflated C hgeo J hJ rho x v) =
      standardInflated C hgeo J hJ rho
        (subgroupEquiv a (C.parabolic b J) (C.parabolic b J) hP x) (T v))

local notation "Z" => standardInflated C hgeo J hJ rho
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (standardInflated C hgeo J hJ rho)
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (standardInflated C hgeo J hJ rho)
local notation "U" => CoinducedAutomorphismSupportR24.transportUnit a
  (C.parabolic b J) hP (standardInflated C hgeo J hJ rho) T hT

include pin hBN hproduct hroot hirr hP T hT in
theorem exists_original_characters
    (Q : ℚ) (hQ : 1 < Q) (hsplit : B2RationalSplitModelInputR30.Input Q)
    (w : Fin 2 → D.W)
    (hpair : ∀ i, pairStabilizes C J rho (w i))
    (hne : ∀ i, w i ≠ 1)
    (hcoset : ∀ i, ∃ p0 q0 : C.parabolic b J,
      a (C.representative (w i)) =
        (p0 : G) * C.representative (w (Fin.revPerm i)) * (q0 : G))
    (A : Fin 2 → IntertwiningMap R R)
    (hsupport : ∀ i, A i ∈ supportSpace (C.parabolic b J) Z (C.representative (w i)))
    (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
      ((Q : ℂ) - 1) • (A i).toLinearMap + (Q : ℂ) • 1)
    (Phi : ℂ ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ (CoxeterMatrix.B 2)
      (fun _ => Q) ≃ₐ[ℂ] IntertwiningMap R R)
    (hPhi : ∀ i, Phi (1 ⊗ₜ[ℚ] generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) i) = A i) :
    ∃ chars : B2RationalSplitModelInputR30.Label → Irr G,
      Function.Injective chars ∧
      (∀ i, Nonempty (Representation.Equiv (chars i).realization.representation
        (blockRepresentation R hsplit Phi i))) ∧
      (∀ chi : Irr G,
        characterInnerProduct
          (Representation.ind (Subgroup.subtype (C.parabolic b J)) Z).character
          (chi : G → ℂ) ≠ 0 ↔ ∃! i, chars i = chi) ∧
      (∀ i g, chars i (a g) = chars (B2SimpleGeneratorSwapR30.swapLabel i) g) := by
  classical
  obtain ⟨chars, hinj, hchars, hcover⟩ := exists_labels R hsplit Phi
  have hact := (original_hecke_equivariance C hgeo pin J hJ rho
    hBN hproduct hroot a hP T hT Q hQ w hpair hne hcoset A hsupport hquad Phi hPhi).2
  have hcov (g : G) : (U).val * R g * (U).inv = R (a g) := by
    rw [CoinducedAutomorphismSupportR24.transportUnit_covariance,
      mul_assoc, (U).val_inv, mul_one]
  have h0 : diagram Q (B2SimpleGeneratorSwapR30.gen Q 0) =
      B2SimpleGeneratorSwapR30.gen Q 1 := diagram_generator Q 0
  have h1 : diagram Q (B2SimpleGeneratorSwapR30.gen Q 1) =
      B2SimpleGeneratorSwapR30.gen Q 0 := diagram_generator Q 1
  have hQne : Q ≠ -1 := ne_of_gt (lt_trans (by norm_num : (-1 : ℚ) < 1) hQ)
  refine ⟨chars, hinj, hchars, ?_, ?_⟩
  · intro chi
    have hind : (Representation.ind (Subgroup.subtype (C.parabolic b J)) Z).character =
        (R).character := Representation.char_iso
          (FiniteIndexInductionEquiv.equiv (C.parabolic b J) Z)
    have hchar : chi.realization.representation.character = (chi : G → ℂ) :=
      chi.realization_character
    rw [hind, characterInnerProduct_comm, ← hchar,
      characterInnerProduct_ne_zero_iff_nonzero_intertwiner]
    exact hcover chi
  · apply B2ConstituentCharacterSwapR31.characters_swap R hsplit Phi
      chars hchars hQne (diagram Q) h0 h1 a U hcov
    intro x
    exact hact x

end Feit.F4MiddleLeviConstituentActionR31
