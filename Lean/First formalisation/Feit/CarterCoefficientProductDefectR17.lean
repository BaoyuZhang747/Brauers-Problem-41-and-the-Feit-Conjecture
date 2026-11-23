import Feit.CarterCoefficientCompositionR17
import Feit.CoefficientThetaRepresentativeChangeR17
import Feit.CarterRepresentativeDefectR15

/-! The actual torus correction in a length-additive coefficient-map product.
The same arbitrary lifts and coefficient maps determine the correction; no
coherent coefficient choices or trivial scalar cocycle is asserted. -/
noncomputable section
namespace Feit.CarterCoefficientProductDefectR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15 CarterCoefficientCompositionR17
open CoefficientThetaCompositionR17 CoefficientThetaRepresentativeChangeR17
open CarterRepresentativeDefectR15 ParabolicLeviProjectionR13
open RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem product_representative_mem_normalizer (J : Finset I) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J) :
    C.representative (w * v) ∈ Subgroup.normalizer (C.levi J : Set G) := by
  have hwv : C.imageSimple (w * v) J = J := by
    rw [CarterAdditiveGalleryR15.imageSimple_mul, hv, hw]
  exact lift_mem_normalizer C hBN hroot J (w * v) hwv
    (C.lift (w * v)) (C.lift_quotient (w * v))

theorem coefficientThetaMap_comp_chosen (hgeo : StandardLeviSplits C)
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
    ∃ t : D.T, (n : G) * (m : G) = C.representative (w * v) * (t : G) ∧
      ∃ hQ : ∀ l x,
        ((T * S) * rho (Subgroup.inclusion (torus_le_levi C J) t)⁻¹)
          (rho (inverseLeviAction (C.levi J) (C.representative (w * v))
            (product_representative_mem_normalizer C hBN hroot J w v hw hv) l) x) =
        rho l (((T * S) * rho (Subgroup.inclusion (torus_le_levi C J) t)⁻¹) x),
      (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        rho (n : G) (lift_mem_normalizer C hBN hroot J w hw n hn) T hT).comp
        (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
          rho (m : G) (lift_mem_normalizer C hBN hroot J v hv m hm) S hS) =
        coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
          rho (C.representative (w * v))
          (product_representative_mem_normalizer C hBN hroot J w v hw hv)
          ((T * S) * rho (Subgroup.inclusion (torus_le_levi C J) t)⁻¹) hQ := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  have hnm : QuotientGroup.mk' (D.B.subgroupOf D.N) (n * m) = w * v := by
    rw [map_mul, hn, hm]
  obtain ⟨t, ht⟩ := exists_torus_factor C (n * m) (w * v) hnm
  change (n : G) * (m : G) = C.representative (w * v) * (t : G) at ht
  let tL : C.levi J := Subgroup.inclusion (torus_le_levi C J) t
  have hN := lift_mem_normalizer C hBN hroot J w hw n hn
  have hM := lift_mem_normalizer C hBN hroot J v hv m hm
  have hR := product_representative_mem_normalizer C hBN hroot J w v hw hv
  have hNM := (Subgroup.normalizer (C.levi J : Set G)).mul_mem hN hM
  have hRt := (Subgroup.normalizer (C.levi J : Set G)).mul_mem hR
    ((C.levi J).le_normalizer tL.property)
  have hprod := coefficient_covariance_mul (C.levi J) rho (n : G) (m : G)
    hN hM T S hT hS
  have hts : ∀ l x, (T * S) (rho (inverseLeviAction (C.levi J)
      (C.representative (w * v) * (tL : G)) hRt l) x) = rho l ((T * S) x) := by
    intro l x
    have ha : inverseLeviAction (C.levi J)
        (C.representative (w * v) * (tL : G)) hRt l =
        inverseLeviAction (C.levi J) ((n : G) * (m : G)) hNM l := by
      apply Subtype.ext
      simp only [inverseLeviAction_val]
      change (C.representative (w * v) * (t : G))⁻¹ * (l : G) *
          (C.representative (w * v) * (t : G)) =
        ((n : G) * (m : G))⁻¹ * (l : G) * ((n : G) * (m : G))
      rw [ht]
    exact (congrArg (fun q : C.levi J => (T * S) (rho q x)) ha).trans (hprod l x)
  have hQ := right_covariance (C.levi J) rho (C.representative (w * v)) hR tL
    (T * S) hts
  refine ⟨t, ht, hQ, ?_⟩
  have heq : coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      rho ((n : G) * (m : G)) hNM (T * S) hprod =
    coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
      rho (C.representative (w * v) * (tL : G)) hRt (T * S) hts := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (T * S) (theta (K := ℂ) (C.radical b J) ((n : G) * (m : G)) f.val x) =
      (T * S) (theta (K := ℂ) (C.radical b J)
        (C.representative (w * v) * (t : G)) f.val x)
    rw [ht]
  exact (coefficientThetaMap_comp_original C hBN hroot hgeo hstruct hG1Sig hG2Sig
    J hJ w v hw hv hlen n m hn hm rho T S hT hS).trans
      (heq.trans (coefficientThetaMap_right_source (C.parabolic b J) (C.levi J)
        (C.radical b J) le_sup_left le_sup_right (hgeo.full J hJ).disjoint
        (hgeo.full J hJ).product rho (C.representative (w * v)) hR tL (T * S) hts))

end Feit.CarterCoefficientProductDefectR17
