import Feit.CarterCoefficientProductDefectR17

/-! The product of actual lower coefficient units, corrected by the genuine
right torus defect, has covariance at the chosen product representative.
This coefficient statement needs no ambient length-additivity hypothesis. -/
noncomputable section
namespace Feit.CarterProductCoefficientUnitR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15 CarterCoefficientCompositionR17
open CarterCoefficientProductDefectR17 CarterRepresentativeDefectR15
open CoefficientThetaCompositionR17 CoefficientThetaRepresentativeChangeR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

theorem exists_corrected_product_unit {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    (J : Finset I) (w v : D.W)
    (hw : C.imageSimple w J = J) (hv : C.imageSimple v J = J)
    (n m : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v)
    (rho : Representation K (C.levi J) V) (T S : (Module.End K V)ˣ)
    (hT : ∀ l x, T.val (rho (inverseLeviAction (C.levi J) (n : G)
      (lift_mem_normalizer C hBN hroot J w hw n hn) l) x) = rho l (T.val x))
    (hS : ∀ l x, S.val (rho (inverseLeviAction (C.levi J) (m : G)
      (lift_mem_normalizer C hBN hroot J v hv m hm) l) x) = rho l (S.val x)) :
    ∃ t : D.T, (n : G) * (m : G) = C.representative (w * v) * (t : G) ∧
      ∀ l x, ((T * S) * rho.asGroupHom
        (Subgroup.inclusion (torus_le_levi C J) t)⁻¹).val
          (rho (inverseLeviAction (C.levi J) (C.representative (w * v))
            (product_representative_mem_normalizer C hBN hroot J w v hw hv) l) x) =
        rho l (((T * S) * rho.asGroupHom
          (Subgroup.inclusion (torus_le_levi C J) t)⁻¹).val x) := by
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
    hN hM T.val S.val hT hS
  have hts : ∀ l x, (T.val * S.val) (rho (inverseLeviAction (C.levi J)
      (C.representative (w * v) * (tL : G)) hRt l) x) =
      rho l ((T.val * S.val) x) := by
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
    exact (congrArg (fun l : C.levi J => (T.val * S.val) (rho l x)) ha).trans
      (hprod l x)
  refine ⟨t, ht, ?_⟩
  exact right_covariance (C.levi J) rho (C.representative (w * v)) hR tL
    (T.val * S.val) hts

end Feit.CarterProductCoefficientUnitR17
