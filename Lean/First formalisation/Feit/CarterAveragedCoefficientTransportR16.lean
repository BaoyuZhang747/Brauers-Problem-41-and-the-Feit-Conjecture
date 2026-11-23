import Feit.CarterPairThetaTransportR16
import Feit.CarterSourceFieldCharacterR15
import Feit.CyclicLiftThetaPowerR14

/-! Actual averaged transport of a coefficient-times-theta value. The same
source extension supplies the field character and the coefficient unit.
The extra average is handled by the proved pair-theta identity. This is a
value identity on the original induced carrier, before support-line or
chosen Hecke-basis identification. -/
noncomputable section
namespace Feit.CarterAveragedCoefficientTransportR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterMovingRankOneR15
open CarterOffGammaRawReverseR15 CarterThetaCoefficientReturnR14
open CarterRelativeActionR14 RadicalSemilinearReturnR13
open CyclicLiftSourceTransportR14 (sourceUnit lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem averaged_coefficient_value {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (phi : FieldAction C pin)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J : Finset I) (hJ : J ⊆ b.support) (u v : D.W)
    (hu : C.imageSimple u J = J) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hpair : pairStabilizes C J rho v)
    (Xi : Representation ℂ
      (CyclicLiftQuotientR14.carrier phi.phi (C.levi J) (C.representative u))
      (Fin d → ℂ))
    (hext : ∀ l : C.levi J,
      Xi (lowerHom phi.phi (C.levi J) (C.representative u) l) = rho l)
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho))
    (T : Module.End ℂ (Fin d → ℂ))
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    let A := sourceUnit phi.phi (C.levi J) (C.representative u) Xi
    rationalTheta (K := ℂ) (C.radical b J) (C.representative u)
        (z ^ C.coxeter.length u)
        (transport phi.phi A.val (T.compLeft G
          (rationalTheta (K := ℂ) (C.radical b J) (C.representative v)
            (z ^ C.coxeter.length v) f.val))) =
      (A.val * T * A.inv).compLeft G
        (rationalTheta (K := ℂ) (C.radical b J)
          (C.representative u * C.representative v * (C.representative u)⁻¹)
          (z ^ C.coxeter.length (u * v * u⁻¹))
          (rationalTheta (K := ℂ) (C.radical b J) (C.representative u)
            (z ^ C.coxeter.length u) (transport phi.phi A.val f.val))) := by
  let A := sourceUnit phi.phi (C.levi J) (C.representative u) Xi
  let U := C.radical b J
  let n := C.representative u
  let m := C.representative v
  let c := z ^ C.coxeter.length u
  let e := z ^ C.coxeter.length v
  let t := z ^ C.coxeter.length (u * v * u⁻¹)
  have hchar := CarterSourceFieldCharacterR15.field_moved_character
    C hBN hroot phi J u hu rho Xi hext
  have htheta : rationalTheta (K := ℂ) U n c (rationalTheta (K := ℂ) U m e f.val) =
      rationalTheta (K := ℂ) U (n * m * n⁻¹) t
        (rationalTheta (K := ℂ) U n c f.val) :=
    CarterPairThetaTransportR16.theta_transport C hBN hroot hgeo longest
      htwo hunramified hequal pin phi hproduct hcomm hG1 hG2 J hJ u v hu
      rho hirr hcusp hpair hchar hpositive (C.lift u) (C.lift v)
      (C.lift_quotient u) (C.lift_quotient v) f z hz
  have hA (g : G → Fin d → ℂ) :
      rationalTheta (K := ℂ) U n c (transport phi.phi A.val g) =
        transport phi.phi A.val (rationalTheta (K := ℂ) U n c g) :=
    LinearMap.congr_fun (CyclicLiftThetaPowerR14.rationalTheta_transport_commute
      phi.phi A.val U n c (phi.radical_map b J) (phi.fixes_representatives u)).eq g
  have hT (g : G → Fin d → ℂ) :
      rationalTheta (K := ℂ) U n c (T.compLeft G g) =
        T.compLeft G (rationalTheta (K := ℂ) U n c g) := by
    have hU : U.map (1 : MulAut G).toMonoidHom = U := by
      change U.map (MonoidHom.id G) = U
      exact Subgroup.map_id U
    have h := RadicalAverageTransportR14.transport_rationalTheta (1 : MulAut G) T U n c
    rw [hU] at h
    exact (LinearMap.congr_fun h g).symm
  have hcoef (g : G → Fin d → ℂ) :
      transport phi.phi A.val (T.compLeft G g) =
        (A.val * T * A.inv).compLeft G (transport phi.phi A.val g) := by
    funext x
    have hi := LinearMap.congr_fun A.inv_val (g (phi.phi.symm x))
    change A.inv (A.val (g (phi.phi.symm x))) = g (phi.phi.symm x) at hi
    change A.val (T (g (phi.phi.symm x))) =
      A.val (T (A.inv (A.val (g (phi.phi.symm x)))))
    rw [hi]
  have htarget (g : G → Fin d → ℂ) :
      transport phi.phi A.val (rationalTheta (K := ℂ) U (n * m * n⁻¹) t g) =
        rationalTheta (K := ℂ) U (n * m * n⁻¹) t (transport phi.phi A.val g) := by
    have h := RadicalAverageTransportR14.transport_rationalTheta
      phi.phi A.val U (n * m * n⁻¹) t
    have hU : U.map phi.phi.toMonoidHom = U := phi.radical_map b J
    have hn : phi.phi (n * m * n⁻¹) = n * m * n⁻¹ := by
      dsimp only [n, m]
      rw [map_mul, map_mul, map_inv, phi.fixes_representatives u,
        phi.fixes_representatives v]
    rw [hU, hn] at h
    exact LinearMap.congr_fun h g
  change rationalTheta (K := ℂ) U n c
      (transport phi.phi A.val (T.compLeft G (rationalTheta (K := ℂ) U m e f.val))) =
    (A.val * T * A.inv).compLeft G (rationalTheta (K := ℂ) U (n * m * n⁻¹) t
      (rationalTheta (K := ℂ) U n c (transport phi.phi A.val f.val)))
  rw [hA, hT, htheta, hcoef, htarget, ← hA]

end Feit.CarterAveragedCoefficientTransportR16
