import Feit.CarterOriginalCorrectedReturnR16
import Feit.CyclicAutomorphismRepresentationR14

/-! The SAME unit Q from the original Hecke realization determines one cyclic
extension before any coefficient automorphism is given. The literal Q value
and its period are intermediate realization data, supplied by the existing
original realization at the final manuscript endpoint. No source extension,
operator or cyclic extension is chosen again in the coefficient response. -/
noncomputable section
namespace Feit.CarterOriginalFixedCyclicReturnR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterOriginalCorrectedPeriodR16
open CarterArbitraryMovingThetaR15 CarterOriginalCorrectedActionR16
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) (z : ℚ)
  (Q : (Module.End ℂ
    (standardInducedSpace C (standardGeometry C hgeo) J hJ rho))ˣ)
  (hQ : Q.val = corrected C hBN hroot hgeo F J hJ u hu rho Xi hext z)
  (hQr : Q ^ r = 1)

local notation "CP" => standardInducedSpace C (standardGeometry C hgeo) J hJ rho
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu

include hQ in
theorem covariance (g : G) :
    Q.val * induced C hgeo J hJ rho g * Q.inv =
      induced C hgeo J hJ rho (F.phi g) := by
  have hc : Q.val * induced C hgeo J hJ rho g =
      induced C hgeo J hJ rho (F.phi g) * Q.val := by
    rw [hQ]
    exact corrected_mul C hgeo J hJ rho hBN hroot F u hu Xi hext z g
  rw [hc, mul_assoc, Q.val_inv, mul_one]

/-- This definition is independent of the coefficient automorphism. -/
def extension : Representation ℂ (CyclicAutomorphismAmbient.Ambient F.phi) CP :=
  CyclicAutomorphismRepresentationR14.representation F.phi
    (induced C hgeo J hJ rho) Q
    (covariance C hBN hroot hgeo F J hJ u hu rho Xi hext z Q hQ)
    (by rw [horder]; exact hQr)

local notation "E" => extension C hBN hroot hgeo F J hJ u hu rho Xi hext
  r horder z Q hQ hQr

theorem extension_inl (g : G) :
    E (SemidirectProduct.inl g) = induced C hgeo J hJ rho g :=
  CyclicAutomorphismRepresentationR14.representation_inl F.phi
    (induced C hgeo J hJ rho) Q
    (covariance C hBN hroot hgeo F J hJ u hu rho Xi hext z Q hQ)
    (by rw [horder]; exact hQr) g

theorem extension_generator :
    E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) = Q.val :=
  CyclicAutomorphismRepresentationR14.representation_generator F.phi
    (induced C hgeo J hJ rho) Q
    (covariance C hBN hroot hgeo F J hJ u hu rho Xi hext z Q hQ)
    (by rw [horder]; exact hQr)

include hweyl in
theorem exists_return (hirr : Representation.IsIrreducible rho)
    (gamma : ℂ ≃+* ℂ) (hfix : ∀ l : C.levi J, gamma (rho.character l) = rho.character l) :
    letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    ∃ nu : carrier F.phi (C.levi J) (C.representative u) ⧸
        (lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (C.representative u)) →* ℂˣ,
      ∃ A : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ),
      ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP,
        (∀ h x, A (Xi h x) = (nu (QuotientGroup.mk'
          ((lower F.phi (C.levi J)).subgroupOf
            (carrier F.phi (C.levi J) (C.representative u))) h) : ℂ) • Xi h (A x)) ∧
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise gamma A f.val) ∧
        (∀ g f, AC (induced C hgeo J hJ rho g f) = induced C hgeo J hJ rho g (AC f)) ∧
        (∀ f : CP, AC (Q.val f) =
          (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
            r horder (F.fixes_representatives u)
            (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu
              (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • Q.val (AC f)) ∧
        ∀ a f, AC (E a f) =
          (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
            r horder (F.fixes_representatives u)
            (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu
              (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : ℂ) •
            E a (AC f) := by
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  obtain ⟨nu, A, AC, hXi, hval, hnormal, hD⟩ :=
    CarterOriginalCorrectedReturnR16.exists_return C hBN hroot hgeo
      F J hJ u hu rho hirr Xi hext gamma hfix r horder hweyl
  have hSQ : ∀ f : CP, AC (Q.val f) =
      (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
        r horder (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu
          (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • Q.val (AC f) := by
    intro f
    rw [hQ]
    exact hD z f
  refine ⟨nu, A, AC, hXi, hval, hnormal, hSQ, ?_⟩
  intro a f
  exact CyclicAutomorphismRepresentationR14.representation_semilinear_return
    F.phi (induced C hgeo J hJ rho) Q
    (covariance C hBN hroot hgeo F J hJ u hu rho Xi hext z Q hQ)
    (by rw [horder]; exact hQr) gamma AC
    (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
      r horder (F.fixes_representatives u)
      (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu)
    hnormal hSQ a f

end Feit.CarterOriginalFixedCyclicReturnR24
