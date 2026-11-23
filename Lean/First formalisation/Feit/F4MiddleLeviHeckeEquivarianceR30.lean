import Feit.F4MiddleLeviExceptionalSupportR30
import Feit.HeckeDiagramEquivarianceR18
import Feit.HeckeScalarExtensionR18
import Mathlib.Data.Fin.Rev

/-! The original exceptional source operator conjugates the SAME normalized
middle-Levi generators by the literal B2 diagram swap. Generator induction
then gives its action on the entire rational Hecke algebra in the original
complex coinduced carrier. The full coefficient comparison is explicit;
its construction by rational generator descent is a separate caller. No
normalized generator swap or constituent permutation is an input. -/
noncomputable section
open scoped TensorProduct
namespace Feit.F4MiddleLeviHeckeEquivarianceR30
open Representation CoxeterHeckePresentationR2

private theorem matrix_rev (i j : Fin 2) :
    CoxeterMatrix.B 2 (Fin.revPerm i) (Fin.revPerm j) = CoxeterMatrix.B 2 i j := by
  fin_cases i <;> fin_cases j <;> rfl

def diagram (Q : ℚ) :
    CoxeterHeckePresentationR2.Algebra ℚ (CoxeterMatrix.B 2) (fun _ => Q) ≃ₐ[ℚ]
      CoxeterHeckePresentationR2.Algebra ℚ (CoxeterMatrix.B 2) (fun _ => Q) :=
  HeckeDiagramAutomorphismR18.automorphism ℚ (CoxeterMatrix.B 2) (fun _ => Q)
    Fin.revPerm matrix_rev (fun _ => rfl)

theorem diagram_generator (Q : ℚ) (i : Fin 2) :
    diagram Q (generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) i) =
      generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) (Fin.revPerm i) :=
  HeckeDiagramAutomorphismR18.automorphism_generator _ _ _ _ _ _ i

private def endEmbedding {H V : Type*} [Group H]
    [AddCommGroup V] [Module ℂ V] (rho : Representation ℂ H V) :
    IntertwiningMap rho rho →ₐ[ℂ] Module.End ℂ V where
  toFun T := T.toLinearMap
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' r := by
    ext v
    rfl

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

include pin hBN hproduct hroot hirr in
theorem original_hecke_equivariance
    (Q : ℚ) (hQ : 1 < Q)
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
    (∀ i, (U).val.comp ((A i).toLinearMap.comp (U).inv) =
      (A (Fin.revPerm i)).toLinearMap) ∧
    ∀ x, (U).val.comp ((Phi (1 ⊗ₜ[ℚ] x)).toLinearMap.comp (U).inv) =
      (Phi (1 ⊗ₜ[ℚ] diagram Q x)).toLinearMap := by
  have hgen (i : Fin 2) : (U).val.comp ((A i).toLinearMap.comp (U).inv) =
      (A (Fin.revPerm i)).toLinearMap := by
    have h := (F4MiddleLeviExceptionalSupportR30.normalized_supported_transport
      C hgeo pin J hJ rho hBN hproduct hroot a hP T hT
      (w i) (w (Fin.revPerm i)) (hpair _) (hne _) (hcoset i)
      (A i) (A (Fin.revPerm i)) (hsupport i) (hsupport _) Q Q hQ hQ
      (hquad i) (hquad _)).1
    exact congrArg IntertwiningMap.toLinearMap h
  refine ⟨hgen, ?_⟩
  let E : CoxeterHeckePresentationR2.Algebra ℚ (CoxeterMatrix.B 2) (fun _ => Q)
      →ₐ[ℚ] Module.End ℂ CP :=
    (((endEmbedding R).comp Phi.toAlgHom).restrictScalars ℚ).comp
      _root_.Algebra.TensorProduct.includeRight
  let F : Module.End ℂ CP →ₐ[ℚ] Module.End ℂ CP :=
    (((LinearMap.GeneralLinearGroup.toLinearEquiv (U)).conjAlgEquiv ℂ).toAlgHom).restrictScalars ℚ
  have heq : F.comp E = E.comp (diagram Q).toAlgHom := by
    apply CoxeterHeckePresentationR2.hom_ext ℚ (A := Module.End ℂ CP)
      (CoxeterMatrix.B 2) (fun _ => Q)
      (f := F.comp E) (g := E.comp (diagram Q).toAlgHom)
    intro i
    change (U).val.comp
      ((Phi (1 ⊗ₜ[ℚ] generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) i)).toLinearMap.comp (U).inv) =
      (Phi (1 ⊗ₜ[ℚ] diagram Q
        (generator ℚ (CoxeterMatrix.B 2) (fun _ => Q) i))).toLinearMap
    rw [diagram_generator, hPhi, hPhi]
    exact hgen i
  intro x
  exact congrArg (fun f : CoxeterHeckePresentationR2.Algebra ℚ (CoxeterMatrix.B 2)
    (fun _ => Q) →ₐ[ℚ] Module.End ℂ CP => f x) heq

end Feit.F4MiddleLeviHeckeEquivarianceR30
