import Feit.CoefficientThetaCompositionR17
import Feit.CarterLiftCompositionR15

/-! Length-additive multiplication of the SAME original coefficient averages.
The representative and coefficient on the right are their literal products.
The original-input specialization retains its existing structural domain;
no coherent coefficient choices or section multiplication is inferred. -/
noncomputable section
namespace Feit.CarterCoefficientCompositionR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15 CoefficientThetaCompositionR17
open CarterArbitraryMovingThetaR15 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem lift_mem_normalizer (J : Finset I) (w : D.W)
    (hw : C.imageSimple w J = J) (n : D.N)
    (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w) :
    (n : G) ∈ Subgroup.normalizer (C.levi J : Set G) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  exact levi_conjugate_lift C hBN hroot J J w hw n hn

theorem coefficientThetaMap_comp_lifts (hgeo : StandardLeviSplits C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J : Finset I) (hJ : J ⊆ b.support) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J)
    (hlen : C.coxeter.length (w * v) = C.coxeter.length w + C.coxeter.length v)
    (n m : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (T S : Module.End ℂ (Fin d → ℂ))
    (hT : ∀ l x, T (rho (inverseLeviAction (C.levi J) (n : G)
      (lift_mem_normalizer C hBN hroot J w hw n hn) l) x) = rho l (T x))
    (hS : ∀ l x, S (rho (inverseLeviAction (C.levi J) (m : G)
      (lift_mem_normalizer C hBN hroot J v hv m hm) l) x) = rho l (S x)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      rho (n : G) (lift_mem_normalizer C hBN hroot J w hw n hn) T hT).comp
      (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        rho (m : G) (lift_mem_normalizer C hBN hroot J v hv m hm) S hS) =
      coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        rho ((n : G) * (m : G))
        ((Subgroup.normalizer (C.levi J : Set G)).mul_mem
          (lift_mem_normalizer C hBN hroot J w hw n hn)
          (lift_mem_normalizer C hBN hroot J v hv m hm)) (T * S)
        (coefficient_covariance_mul (C.levi J) rho (n : G) (m : G)
          (lift_mem_normalizer C hBN hroot J w hw n hn)
          (lift_mem_normalizer C hBN hroot J v hv m hm) T S hT hS) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change coefficientTheta (C.radical b J) (n : G) T
      (coefficientTheta (C.radical b J) (m : G) S f.val) =
    coefficientTheta (C.radical b J) ((n : G) * (m : G)) (T * S) f.val
  rw [coefficientTheta_comp_apply]
  have hraw := CarterLiftCompositionR15.full_comp_lifts C hBN hroot hgeo hG1 hG2
    J J J hJ hJ hJ w v hv hw hlen n m hn hm rho f
  exact congrArg (fun g : G → Fin d → ℂ => (T * S).compLeft G g) hraw


/- The exact original geometric signatures are applied to the SAME structural
domain. This is reuse of the original inputs, not an unconditional constructor. -/
theorem coefficientThetaMap_comp_original (hgeo : StandardLeviSplits C)
    (hstruct : StructuralDomain C p)
    (hG1Sig : ReducedGeometrySignature C p) (hG2Sig : AdditiveGeometrySignature C p)
    (J : Finset I) (hJ : J ⊆ b.support) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J)
    (hlen : C.coxeter.length (w * v) = C.coxeter.length w + C.coxeter.length v)
    (n m : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (T S : Module.End ℂ (Fin d → ℂ))
    (hT : ∀ l x, T (rho (inverseLeviAction (C.levi J) (n : G)
      (lift_mem_normalizer C hBN hroot J w hw n hn) l) x) = rho l (T x))
    (hS : ∀ l x, S (rho (inverseLeviAction (C.levi J) (m : G)
      (lift_mem_normalizer C hBN hroot J v hv m hm) l) x) = rho l (S x)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      rho (n : G) (lift_mem_normalizer C hBN hroot J w hw n hn) T hT).comp
      (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        rho (m : G) (lift_mem_normalizer C hBN hroot J v hv m hm) S hS) =
      coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        rho ((n : G) * (m : G))
        ((Subgroup.normalizer (C.levi J : Set G)).mul_mem
          (lift_mem_normalizer C hBN hroot J w hw n hn)
          (lift_mem_normalizer C hBN hroot J v hv m hm)) (T * S)
        (coefficient_covariance_mul (C.levi J) rho (n : G) (m : G)
          (lift_mem_normalizer C hBN hroot J w hw n hn)
          (lift_mem_normalizer C hBN hroot J v hv m hm) T S hT hS) := by
  exact coefficientThetaMap_comp_lifts C hBN hroot hgeo (hG1Sig hstruct) (hG2Sig hstruct)
    J hJ w v hw hv hlen n m hn hm rho T S hT hS

end Feit.CarterCoefficientCompositionR17
