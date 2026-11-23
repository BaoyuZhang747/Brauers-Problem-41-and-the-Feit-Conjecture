import Feit.CoinducedAutomorphismSupportR24
import Feit.CarterPositiveSupportUniquenessR16
import Feit.CyclicLiftInflatedSourceR14
import Feit.CarterFieldSubgroupStabilityR14

/-! The original field operator from the prescribed extension of the Levi
source fixes every retained positive-quadratic support operator. Source
covariance and support-line invariance are derived; no square normalization,
Hecke centrality, primitive choice or correction matrix is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFieldSupportedFixedR24
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 ParabolicLeviProjectionR13
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open CyclicLiftSourceTransportR14 (sourceUnit lowerHom action)
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

local notation "Z" => MonoidHom.comp rho
  (LeviSplit.projection (StandardLeviSplits.full hgeo J hJ))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J)) Z
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J)) Z
local notation "a" => action F.phi (lift F.phi (1 : G))
local notation "T" => LinearMap.GeneralLinearGroup.toLinearEquiv
  (sourceUnit F.phi (C.levi J) 1 Xi)

theorem field_action_eq : a = F.phi := by
  rw [CyclicLiftSourceTransportR14.action_lift, map_one, one_mul]

theorem parabolic_stable : (C.parabolic b J).map (a).toMonoidHom = C.parabolic b J := by
  rw [field_action_eq]
  exact F.parabolic_map b J

include hext in
theorem inflated_covariance (p : C.parabolic b J) (v : Fin d → ℂ) :
    T (Z p v) = Z (subgroupEquiv a (C.parabolic b J) (C.parabolic b J)
      (parabolic_stable C F J) p) (T v) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  exact CyclicLiftInflatedSourceR14.source_inflate_covariance
    F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) Xi rho hext
    (C.parabolic b J) (C.radical b J) (C.parabolic b J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    (parabolic_stable C F J) (by
      intro x hx
      rw [field_action_eq]
      have hm : F.phi x ∈ (C.radical b J).map F.phi.toMonoidHom := ⟨x, hx, rfl⟩
      simpa only [F.radical_map b J] using hm) p v

def fieldEquiv : CP ≃ₗ[ℂ] CP :=
  (CoinducedCoefficientTransportR13.equiv a (C.parabolic b J) (C.parabolic b J)
    (parabolic_stable C F J) Z Z T
    (inflated_covariance C hgeo F J hJ rho Xi hext)).toLinearEquiv

theorem fieldEquiv_apply (f : CP) (x : G) :
    (fieldEquiv C hgeo F J hJ rho Xi hext f).val x =
      (sourceUnit F.phi (C.levi J) 1 Xi).val (f.val (F.phi.symm x)) := by
  change T (f.val ((a).symm x)) = _
  rw [field_action_eq]
  rfl

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) [hirr : IsIrreducible rho]

include hBN hproduct hroot hirr in
theorem normalized_supported_fixed (w : D.W) (hw : pairStabilizes C J rho w)
    (hwne : w ≠ 1) (A : IntertwiningMap R R)
    (hA : A ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) Z (C.representative w))
    (q : ℚ) (hq : 1 < q)
    (hquad : A.toLinearMap * A.toLinearMap =
      ((q : ℂ) - 1) • A.toLinearMap + (q : ℂ) • 1) (f : CP) :
    fieldEquiv C hgeo F J hJ rho Xi hext (A f) =
      A (fieldEquiv C hgeo F J hJ rho Xi hext f) := by
  let e := fieldEquiv C hgeo F J hJ rho Xi hext
  let B := CoinducedAutomorphismSupportR24.conjugate a (C.parabolic b J)
    (parabolic_stable C F J) Z T (inflated_covariance C hgeo F J hJ rho Xi hext) A
  have hn : a (C.representative w) = C.representative w := by
    rw [field_action_eq]
    exact F.fixes_representatives w
  have hB : B ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) Z (C.representative w) :=
    CoinducedAutomorphismSupportR24.conjugate_fixed_support a (C.parabolic b J)
      (parabolic_stable C F J) Z T (inflated_covariance C hgeo F J hJ rho Xi hext)
      (C.representative w) hn A hA
  have hBquad : B.toLinearMap * B.toLinearMap =
      ((q : ℂ) - 1) • B.toLinearMap + (q : ℂ) • 1 := by
    have hconj : e.conjAlgEquiv ℂ A.toLinearMap = B.toLinearMap := by
      apply LinearMap.ext
      intro x
      rfl
    have h := congrArg (e.conjAlgEquiv ℂ) hquad
    simpa only [map_mul, map_add, map_smul, map_one, hconj] using h
  have hBA := (CarterPositiveSupportUniquenessR16.positive_supported_unique
    C hBN hproduct hroot hgeo pin J hJ rho w hw hwne
    B A hB hA q q hq hq hBquad hquad).1
  have hv := congrArg (fun B : IntertwiningMap R R => B (e f)) hBA
  change e (A (e.symm (e f))) = A (e f) at hv
  simpa only [e.symm_apply_apply] using hv

end Feit.CarterFieldSupportedFixedR24
