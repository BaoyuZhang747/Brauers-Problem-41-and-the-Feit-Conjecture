import Feit.CoinducedAutomorphismSupportR24
import Feit.CarterPositiveSupportUniquenessR16

/-! Original Harish--Chandra support transport for the exceptional F4
automorphism. The group automorphism and the source intertwiner act on the
same original coinduced functions. A representative-level double-coset
identity gives the target support; positive quadratic uniqueness removes the
scalar. No Hecke-line transport or generator permutation is assumed. -/
noncomputable section
namespace Feit.F4MiddleLeviExceptionalSupportR30
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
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

local notation "P0" => C.parabolic b J
local notation "Z" => standardInflated C hgeo J hJ rho
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (standardInflated C hgeo J hJ rho)
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (standardInflated C hgeo J hJ rho)

variable (a : MulAut G)
  (hP : (C.parabolic b J).map a.toMonoidHom = C.parabolic b J)
  (T : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
  (hT : ∀ (x : C.parabolic b J) (v : Fin d → ℂ),
    T (standardInflated C hgeo J hJ rho x v) =
      standardInflated C hgeo J hJ rho
        (subgroupEquiv a (C.parabolic b J) (C.parabolic b J) hP x) (T v))

include hBN hproduct hroot pin hirr in
theorem normalized_supported_transport
    (w w' : D.W) (hw' : pairStabilizes C J rho w') (hw'ne : w' ≠ 1)
    (hcoset : ∃ p q : P0,
      a (C.representative w) = (p : G) * C.representative w' * (q : G))
    (A A' : IntertwiningMap R R)
    (hA : A ∈ supportSpace P0 Z (C.representative w))
    (hA' : A' ∈ supportSpace P0 Z (C.representative w'))
    (q q' : ℚ) (hq : 1 < q) (hq' : 1 < q')
    (hquad : A.toLinearMap * A.toLinearMap =
      ((q : ℂ) - 1) • A.toLinearMap + (q : ℂ) • 1)
    (hquad' : A'.toLinearMap * A'.toLinearMap =
      ((q' : ℂ) - 1) • A'.toLinearMap + (q' : ℂ) • 1) :
    CoinducedAutomorphismSupportR24.conjugate a P0 hP Z T hT A = A' ∧ q = q' := by
  classical
  let e : CP ≃ₗ[ℂ] CP :=
    (CoinducedCoefficientTransportR13.equiv a P0 P0 hP Z Z T hT).toLinearEquiv
  let B := CoinducedAutomorphismSupportR24.conjugate a P0 hP Z T hT A
  have hB0 : B ∈ supportSpace P0 Z (a (C.representative w)) :=
    CoinducedAutomorphismSupportR24.conjugate_support a P0 hP Z T hT
      (C.representative w) A hA
  have hB : B ∈ supportSpace P0 Z (C.representative w') := by
    intro v x hx
    apply hB0 v x
    rintro ⟨p, q, hpq⟩
    apply hx
    obtain ⟨p0, q0, ha⟩ := hcoset
    refine ⟨p * p0, q0 * q, ?_⟩
    simpa only [ha, Subgroup.coe_mul, mul_assoc] using hpq
  have hBquad : B.toLinearMap * B.toLinearMap =
      ((q : ℂ) - 1) • B.toLinearMap + (q : ℂ) • 1 := by
    have hconj : e.conjAlgEquiv ℂ A.toLinearMap = B.toLinearMap := by
      apply LinearMap.ext
      intro x
      rfl
    have h := congrArg (e.conjAlgEquiv ℂ) hquad
    simpa only [map_mul, map_add, map_smul, map_one, hconj] using h
  exact CarterPositiveSupportUniquenessR16.positive_supported_unique
    C hBN hproduct hroot hgeo pin J hJ rho w' hw' hw'ne
    B A' hB hA' q q' hq hq' hBquad hquad'

end Feit.F4MiddleLeviExceptionalSupportR30
