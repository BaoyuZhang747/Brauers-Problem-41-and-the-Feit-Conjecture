import Feit.CarterCoefficientProductDefectR17
import Feit.CarterCoefficientSchurR15

/-! The actual nonzero scalar in a length-additive product, relative to a
specified coefficient unit at the chosen product representative. The same
torus-corrected unit equation is retained, without any scalar-one assertion. -/
noncomputable section
namespace Feit.CarterCoefficientProductScalarR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15 CarterCoefficientCompositionR17
open CarterCoefficientProductDefectR17 CarterRepresentativeDefectR15
open CyclicIrreducibleExtension

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

theorem exists_scalar_product (hgeo : StandardLeviSplits C)
    (hstruct : StructuralDomain C p)
    (hG1Sig : ReducedGeometrySignature C p) (hG2Sig : AdditiveGeometrySignature C p)
    (J : Finset I) (hJ : J ⊆ b.support) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J)
    (hlen : C.coxeter.length (w * v) = C.coxeter.length w + C.coxeter.length v)
    (n m : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [Representation.IsIrreducible rho]
    (T S Q : (Module.End ℂ (Fin d → ℂ))ˣ)
    (hT : ∀ l x, T.val (rho (inverseLeviAction (C.levi J) (n : G)
      (lift_mem_normalizer C hBN hroot J w hw n hn) l) x) = rho l (T.val x))
    (hS : ∀ l x, S.val (rho (inverseLeviAction (C.levi J) (m : G)
      (lift_mem_normalizer C hBN hroot J v hv m hm) l) x) = rho l (S.val x))
    (hQ : ∀ l x, Q.val (rho (inverseLeviAction (C.levi J) (C.representative (w * v))
      (product_representative_mem_normalizer C hBN hroot J w v hw hv) l) x) =
        rho l (Q.val x)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    ∃ t : D.T, (n : G) * (m : G) = C.representative (w * v) * (t : G) ∧
      ∃ c : ℂˣ, (T * S) * rho.asGroupHom (Subgroup.inclusion (torus_le_levi C J) t)⁻¹ =
        scalarUnit c * Q ∧
      (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        rho (n : G) (lift_mem_normalizer C hBN hroot J w hw n hn) T.val hT).comp
        (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
          rho (m : G) (lift_mem_normalizer C hBN hroot J v hv m hm) S.val hS) =
        (c : ℂ) • coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
          rho (C.representative (w * v))
          (product_representative_mem_normalizer C hBN hroot J w v hw hv) Q.val hQ := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  obtain ⟨t, ht, hU, hop⟩ := coefficientThetaMap_comp_chosen C hBN hroot hgeo hstruct
    hG1Sig hG2Sig J hJ w v hw hv hlen n m hn hm rho T.val S.val hT hS
  let U : (Module.End ℂ (Fin d → ℂ))ˣ :=
    (T * S) * rho.asGroupHom (Subgroup.inclusion (torus_le_levi C J) t)⁻¹
  have hUc : ∀ l x, U.val (rho (inverseLeviAction (C.levi J)
      (C.representative (w * v))
      (product_representative_mem_normalizer C hBN hroot J w v hw hv) l) x) =
      rho l (U.val x) := hU
  obtain ⟨c, hc⟩ := CarterCoefficientSchurR15.exists_scalar (C.levi J) rho
    (C.representative (w * v))
    (product_representative_mem_normalizer C hBN hroot J w v hw hv) U hUc Q hQ
  have hval : U.val = (c : ℂ) • Q.val := by
    have hh := congrArg Units.val hc
    change U.val = ((c : ℂ) • (1 : Module.End ℂ (Fin d → ℂ))) * Q.val at hh
    simpa only [smul_mul_assoc, one_mul] using hh
  refine ⟨t, ht, c, hc, ?_⟩
  exact hop.trans (coefficientThetaMap_eq_smul (C.parabolic b J) (C.levi J)
    (C.radical b J) le_sup_left le_sup_right (hgeo.full J hJ).disjoint
    (hgeo.full J hJ).product rho (C.representative (w * v))
    (product_representative_mem_normalizer C hBN hroot J w v hw hv) Q.val hQ U.val hUc
    (c : ℂ) hval)

end Feit.CarterCoefficientProductScalarR17
