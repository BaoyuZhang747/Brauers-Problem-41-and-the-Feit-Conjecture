import Feit.OriginalBDRDesignatedSourceR57
import Feit.TrialityOriginalDualCentralizerR51
import Feit.FiniteModelFixedInclusionR12
import Feit.TypeAProductSpecialPointsCoreR10

/-! The original opposite-dual product parameter and its FULL centralizer.
The parameter is constructed from the same distinguished original Levi point
using positive powers and the canonical product scheme isomorphism. The
geometric centralizer deduction uses the retained original tuple theorem.
Only the fixed actual model's smooth-centralizer/density consequence is a
precise cited input; neither a parameter nor centralizer containment is an
independent selected outcome. Original model/root/point interpretations remain
explicit applicability conditions. No source inhabitant is asserted. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalFullCentralizerR58
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeProductNormalizerR8
open GeneralReductiveDLSourceR57

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {F k TD : Type} [Field F] [Fintype F] [Field k] [Algebra F k] [Group TD]
  (B0star : Model F k) (m : ℕ) (hmPositive : 0 < m)
  (LdualScheme : Grp (Over (Spec (CommRingCat.of k))))
  (psiLstar FLstar : End LdualScheme) (hDualPower : psiLstar ^ m = FLstar)
  (dualLevi : Subgroup TD) (FD : TD →* TD)
  (eTD : (base k ⟶ LdualScheme.X) ≃* dualLevi)
  (hTD_F : ∀ y, (eTD (pointEnd k FLstar y)).val = FD (eTD y).val)
  (eStar : B0star.M ≅ CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1))
  (hStar : B0star.sigmaM ≫ eStar.hom = eStar.hom ≫
    TrialityOriginalDualCycleR51.dualPhi k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar)

/-- Positive opposite-cycle construction, with its literal canonical point
coordinate certificate. The caller obtains t0 from its SAME original t and
proved full-centralizer inclusion in the original Levi. -/
def originalParameter (t0 : dualLevi) (hFt : FD t0.val = t0.val) :
    {s : fixedPoints k B0star.sigmaM //
      GroupSchemeNormTransportR12.pointMap k eStar.hom s.val =
        TrialityOriginalDualCycleR51.dualTuple
          k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar (eTD.symm t0)} := by
  let tPoint : base k ⟶ LdualScheme.X := eTD.symm t0
  have htPoint : (eTD tPoint).val = t0.val :=
    congrArg Subtype.val (eTD.apply_symm_apply t0)
  have htPointFixed : pointEnd k FLstar tPoint = tPoint := by
    apply eTD.injective
    apply Subtype.ext
    rw [hTD_F, htPoint, hFt]
  let sFactor : fixedPoints k FLstar := ⟨tPoint, htPointFixed⟩
  have hDualReturn : FLstar =
      TrialityOriginalRotatedPointsR51.originalF
        k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar := by
    change FLstar = (psiLstar ^ (m - 1 + 1) : End LdualScheme)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hmPositive)]
    exact hDualPower.symm
  let factorCast := MulEquiv.subgroupCongr (congrArg (fixedPoints k) hDualReturn)
  let cycleFixed := TrialityOriginalDualCycleR51.fixedEquiv
    k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar
    (by
      change (𝟙 LdualScheme) ≫ psiLstar = psiLstar ≫ (𝟙 LdualScheme)
      simp only [Category.id_comp, Category.comp_id])
  let sCycle := cycleFixed (factorCast sFactor)
  have hStarInv :
      TrialityOriginalDualCycleR51.dualPhi
          k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar ≫ eStar.inv =
        eStar.inv ≫ B0star.sigmaM := by
    apply (cancel_epi eStar.hom).1
    calc
      _ = (eStar.hom ≫ TrialityOriginalDualCycleR51.dualPhi
            k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar) ≫ eStar.inv :=
        (Category.assoc _ _ _).symm
      _ = (B0star.sigmaM ≫ eStar.hom) ≫ eStar.inv := by rw [← hStar]
      _ = B0star.sigmaM := by
        simp only [Category.assoc, eStar.hom_inv_id, Category.comp_id]
      _ = eStar.hom ≫ (eStar.inv ≫ B0star.sigmaM) := by
        simp only [← Category.assoc, eStar.hom_inv_id, Category.id_comp]
  let starTo := FiniteModelFixedInclusionR12.fixedMap k eStar.hom
    B0star.sigmaM
    (TrialityOriginalDualCycleR51.dualPhi k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar)
    hStar
  let starFrom := FiniteModelFixedInclusionR12.fixedMap k eStar.inv
    (TrialityOriginalDualCycleR51.dualPhi k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar)
    B0star.sigmaM hStarInv
  have hStarBack : starTo (starFrom sCycle) = sCycle := by
    apply Subtype.ext
    change (sCycle.val ≫ eStar.inv.hom.hom) ≫ eStar.hom.hom.hom = sCycle.val
    have he := congrArg (fun f :
        CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1) ⟶
          CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1) =>
        sCycle.val ≫ f.hom.hom) eStar.inv_hom_id
    simpa only [Grp.comp_hom_hom, Grp.id_hom_hom, Category.assoc, Category.comp_id] using he
  refine ⟨starFrom sCycle, ?_⟩
  exact congrArg Subtype.val hStarBack

/-- At the fixed actual original model, the established smoothness/density
criterion upgrades ALL geometric-point containment to all test schemes.
The source is Conrad Remark1.1.13/Lemma2.2.4 and the reduced finite-type
point-density argument in Proposition1.2.3. It is uniform in s, not in free
replacement source records, and is not inhabited by this module. -/
def GeometricCentralizerCriterion (p : ℕ) : Prop :=
  IsAlgClosed k → p.Prime → CharP k p →
  ∀ s : fixedPoints k B0star.sigmaM,
    OriginalBDRDesignatedSourceR57.PrimeToPSemisimple p s →
    (∀ z : base k ⟶ B0star.G.X,
      z * (s.val ≫ (B0star.iM ≫ B0star.iP).hom.hom) =
        (s.val ≫ (B0star.iM ≫ B0star.iP).hom.hom) * z →
      ∃ y : base k ⟶ B0star.M.X, y ≫ (B0star.iM ≫ B0star.iP).hom.hom = z) →
    OriginalBDRDesignatedSourceR57.FullCentralizerInLevi B0star s

variable (GdualScheme : Grp (Over (Spec (CommRingCat.of k))))
  (iLstar : LdualScheme ⟶ GdualScheme) (psiGstar : End GdualScheme)
  (hDualRestrict : psiLstar ≫ iLstar = iLstar ≫ psiGstar)
  (hPsiGeometric : Function.Bijective (pointEnd k psiGstar))
  (eAmbient : (base k ⟶ GdualScheme.X) ≃* TD)
  (hLeviCoordinates : ∀ y,
    eAmbient (GroupSchemeNormTransportR12.pointMap k iLstar y) = (eTD y).val)
  (eG : B0star.G ≅ CyclicEndomorphismFixedR8.product GdualScheme (m - 1 + 1))
  (hDualLeviSquare : (B0star.iM ≫ B0star.iP) ≫ eG.hom =
    eStar.hom ≫ HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (m - 1 + 1)) (fun _ => GdualScheme) (fun _ => LdualScheme) (fun _ => iLstar))

include GdualScheme iLstar psiGstar hDualRestrict hPsiGeometric
  eAmbient hLeviCoordinates eG hDualLeviSquare

/-- The same constructed original parameter has positive prime-to-p order
and FULL schematic centralizer in the actual original product Levi. -/
theorem original_parameter_full_centralizer [IsAlgClosed k]
    (p : ℕ) [CharP k p] (hp : p.Prime)
    (semisimple : Set TD)
    (hSemisimpleOrder : ∀ t ∈ semisimple, FD t = t →
      ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ t ^ n = 1)
    (t0 : dualLevi) (ht : t0.val ∈ semisimple) (hFt : FD t0.val = t0.val)
    (connected : Subgroup TD)
    (hconnected : Subgroup.centralizer ({t0.val} : Set TD) = connected)
    (hLevi : connected ≤ dualLevi)
    (hCentralizerCriterion : GeometricCentralizerCriterion B0star p) :
    let s := (originalParameter B0star m hmPositive LdualScheme psiLstar FLstar hDualPower
      dualLevi FD eTD hTD_F eStar hStar t0 hFt).val
    OriginalBDRDesignatedSourceR57.PrimeToPSemisimple p s ∧
      OriginalBDRDesignatedSourceR57.FullCentralizerInLevi B0star s := by
  let parameterData := originalParameter B0star m hmPositive LdualScheme psiLstar FLstar hDualPower
    dualLevi FD eTD hTD_F eStar hStar t0 hFt
  let dualParameter := parameterData.val
  change OriginalBDRDesignatedSourceR57.PrimeToPSemisimple p dualParameter ∧
    OriginalBDRDesignatedSourceR57.FullCentralizerInLevi B0star dualParameter
  let t : TD := t0.val
  let tPoint : base k ⟶ LdualScheme.X := eTD.symm t0
  have htPoint : (eTD tPoint).val = t := congrArg Subtype.val (eTD.apply_symm_apply t0)
  have hCanonicalCoordinates : GroupSchemeNormTransportR12.pointMap k eStar.hom dualParameter.val =
      TrialityOriginalDualCycleR51.dualTuple
        k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar tPoint := parameterData.property
  obtain ⟨n, hn, hnp, htn⟩ := hSemisimpleOrder t ht hFt
  have hPointPower : tPoint ^ n = 1 := by
    apply eTD.injective
    apply Subtype.ext
    calc
      (eTD (tPoint ^ n)).val = (eTD tPoint).val ^ n :=
        congrArg Subtype.val (map_pow eTD tPoint n)
      _ = t ^ n := congrArg (fun z : TD => z ^ n) htPoint
      _ = 1 := htn
      _ = (eTD 1).val := (congrArg Subtype.val (map_one eTD)).symm
  have hParameterPower : dualParameter ^ n = 1 := by
    apply Subtype.ext
    apply (cancel_mono eStar.hom.hom.hom).1
    change GroupSchemeNormTransportR12.pointMap k eStar.hom (dualParameter.val ^ n) =
      GroupSchemeNormTransportR12.pointMap k eStar.hom 1
    rw [map_pow, hCanonicalCoordinates, ← map_pow, hPointPower, map_one, map_one]
  have hSemisimple : OriginalBDRDesignatedSourceR57.PrimeToPSemisimple p dualParameter :=
    ⟨n, hn, hnp, hParameterPower⟩
  -- The following block is the independently reviewed exact original
  -- full-centralizer application, not an additional supplied containment.

  let iPoint := GroupSchemeNormTransportR12.pointMap k iLstar
  let tAmbient : base k ⟶ GdualScheme.X := iPoint tPoint
  let iProduct := HomogeneousQuotientFiniteProductR8.inclusion k
    (Fin (m - 1 + 1)) (fun _ => GdualScheme) (fun _ => LdualScheme)
    (fun _ => iLstar)
  let productPoint := GroupSchemeNormTransportR12.pointMap k iProduct
  let alphaL := TrialityOriginalDualCycleR51.dualAlpha
    k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar
  let alphaG := TrialityOriginalDualCycleR51.dualAlpha
    k (m - 1) GdualScheme (1 : Aut GdualScheme) psiGstar

  have htAmbient : eAmbient tAmbient = t :=
    (hLeviCoordinates tPoint).trans htPoint
  have hLeviPointLift (z : base k ⟶ GdualScheme.X)
      (hz : eAmbient z ∈ dualLevi) : ∃ y, iPoint y = z := by
    refine ⟨eTD.symm ⟨eAmbient z, hz⟩, ?_⟩
    apply eAmbient.injective
    exact (hLeviCoordinates _).trans
      (congrArg Subtype.val (eTD.apply_symm_apply ⟨eAmbient z, hz⟩))

  have hOriginalGeometricCentralizer :
      Subgroup.centralizer ({tAmbient} : Set (base k ⟶ GdualScheme.X)) ≤
        iPoint.range := by
    intro z hz
    have hzComm := Subgroup.mem_centralizer_singleton_iff.mp hz
    have hTDComm : eAmbient z * t = t * eAmbient z := by
      simpa only [map_mul, htAmbient] using congrArg eAmbient hzComm
    have hzLevi : eAmbient z ∈ dualLevi := by
      apply hLevi
      rw [← hconnected]
      exact Subgroup.mem_centralizer_singleton_iff.mpr hTDComm
    exact hLeviPointLift z hzLevi

  have hAlphaNatural (a : Fin (m - 1 + 1)) (y : base k ⟶ LdualScheme.X) :
      iPoint (pointEnd k (alphaL a) y) = pointEnd k (alphaG a) (iPoint y) := by
    have h := (GroupSchemeNormTransportR12.point_intertwines
      k iLstar psiLstar psiGstar hDualRestrict).iterate_right
        (m - 1 + 1 - a.val) y
    rw [F4ProductFixedPointsR35.point_iteration,
      F4ProductFixedPointsR35.point_iteration] at h
    change iPoint (pointEnd k (psiLstar ^ (m - 1 + 1 - a.val)) y) =
      pointEnd k (psiGstar ^ (m - 1 + 1 - a.val)) (iPoint y)
    exact h

  have hProductCoordinate (w : base k ⟶
      (CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1)).X)
      (a : Fin (m - 1 + 1)) :
      pointProjection k (Fin (m - 1 + 1)) (fun _ => GdualScheme) a (productPoint w) =
        iPoint (pointProjection k (Fin (m - 1 + 1)) (fun _ => LdualScheme) a w) := by
    have h := congrArg (fun f :
        CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1) ⟶ GdualScheme =>
        w ≫ f.hom.hom)
      (HomogeneousQuotientFiniteProductR8.inclusion_projection k
        (Fin (m - 1 + 1)) (fun _ => GdualScheme) (fun _ => LdualScheme)
        (fun _ => iLstar) a)
    simpa only [productPoint, iProduct, iPoint,
      GroupSchemeNormTransportR12.pointMap, pointProjection,
      MonoidHom.coe_mk, OneHom.coe_mk, Grp.comp_hom_hom, Category.assoc] using h

  have hTupleNatural (y : base k ⟶ LdualScheme.X) :
      productPoint (TrialityOriginalDualCycleR51.dualTuple
        k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar y) =
      TrialityOriginalDualCycleR51.dualTuple
        k (m - 1) GdualScheme (1 : Aut GdualScheme) psiGstar (iPoint y) := by
    apply GroupSchemeProductNormalizerR8.underlying_hom_ext
      k (Fin (m - 1 + 1)) (fun _ => GdualScheme)
    intro a
    change pointProjection k (Fin (m - 1 + 1)) (fun _ => GdualScheme) a _ =
      pointProjection k (Fin (m - 1 + 1)) (fun _ => GdualScheme) a _
    rw [hProductCoordinate, TrialityOriginalDualCycleR51.dual_tuple_projection,
      TrialityOriginalDualCycleR51.dual_tuple_projection]
    exact hAlphaNatural a y

  have hProductRange (z : base k ⟶
      (CyclicEndomorphismFixedR8.product GdualScheme (m - 1 + 1)).X)
      (hz : z ∈ TrialityOriginalDualCentralizerR51.dualLeviPoints
        k (m - 1) GdualScheme (1 : Aut GdualScheme) psiGstar iPoint.range) :
      ∃ w, productPoint w = z := by
    have hcoord (a : Fin (m - 1 + 1)) : ∃ y : base k ⟶ LdualScheme.X,
        pointEnd k (alphaG a) (iPoint y) =
          pointProjection k (Fin (m - 1 + 1)) (fun _ => GdualScheme) a z := by
      have ha := (Subgroup.mem_pi Set.univ).mp hz a (Set.mem_univ a)
      obtain ⟨x, hx, hax⟩ := ha
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y, hax⟩
    choose y hy using hcoord
    let w := TypeAProductSpecialPointsR10.assemble k (Fin (m - 1 + 1))
      (fun _ => LdualScheme) (fun a => pointEnd k (alphaL a) (y a))
    refine ⟨w, ?_⟩
    apply GroupSchemeProductNormalizerR8.underlying_hom_ext
      k (Fin (m - 1 + 1)) (fun _ => GdualScheme)
    intro a
    change pointProjection k (Fin (m - 1 + 1)) (fun _ => GdualScheme) a (productPoint w) = _
    rw [hProductCoordinate]
    change iPoint (pointProjection k (Fin (m - 1 + 1)) (fun _ => LdualScheme) a
      (TypeAProductSpecialPointsR10.assemble k (Fin (m - 1 + 1))
        (fun _ => LdualScheme) (fun a => pointEnd k (alphaL a) (y a)))) = _
    rw [TypeAProductSpecialPointsR10.assemble_projection, hAlphaNatural]
    exact hy a

  let modelLeviPoint := GroupSchemeNormTransportR12.pointMap k (B0star.iM ≫ B0star.iP)
  let ambientTo := GroupSchemeNormTransportR12.pointMap k eG.hom
  let leviTo := GroupSchemeNormTransportR12.pointMap k eStar.hom
  let leviFrom := GroupSchemeNormTransportR12.pointMap k eStar.inv

  have hModelSquare (y : base k ⟶ B0star.M.X) :
      ambientTo (modelLeviPoint y) = productPoint (leviTo y) := by
    have h := congrArg (fun f : B0star.M ⟶
        CyclicEndomorphismFixedR8.product GdualScheme (m - 1 + 1) =>
        y ≫ f.hom.hom) hDualLeviSquare
    simpa only [ambientTo, modelLeviPoint, productPoint, leviTo,
      GroupSchemeNormTransportR12.pointMap, MonoidHom.coe_mk, OneHom.coe_mk,
      Grp.comp_hom_hom, Category.assoc] using h
  have hLeviBack (w : base k ⟶
      (CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1)).X) :
      leviTo (leviFrom w) = w := by
    have h := congrArg (fun f :
        CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1) ⟶
        CyclicEndomorphismFixedR8.product LdualScheme (m - 1 + 1) =>
        w ≫ f.hom.hom) eStar.inv_hom_id
    simpa only [leviTo, leviFrom, GroupSchemeNormTransportR12.pointMap,
      MonoidHom.coe_mk, OneHom.coe_mk, Grp.comp_hom_hom, Grp.id_hom_hom,
      Category.assoc, Category.comp_id] using h
  have hAmbientInjective : Function.Injective ambientTo := by
    intro z z' h
    have h' := congrArg (fun w => w ≫ eG.inv.hom.hom) h
    have he := congrArg (fun f : B0star.G ⟶ B0star.G => f.hom.hom) eG.hom_inv_id
    simpa only [ambientTo, GroupSchemeNormTransportR12.pointMap, MonoidHom.coe_mk,
      OneHom.coe_mk, Category.assoc, ← Grp.comp_hom_hom, he,
      Grp.id_hom_hom, Category.comp_id] using h'

  have hOriginalParameter : ambientTo (modelLeviPoint dualParameter.val) =
      TrialityOriginalDualCycleR51.dualTuple
        k (m - 1) GdualScheme (1 : Aut GdualScheme) psiGstar tAmbient := by
    rw [hModelSquare]
    have hs : leviTo dualParameter.val = TrialityOriginalDualCycleR51.dualTuple
        k (m - 1) LdualScheme (1 : Aut LdualScheme) psiLstar tPoint :=
      hCanonicalCoordinates
    rw [hs]
    exact hTupleNatural tPoint

  have hGeometricFactor (z : base k ⟶ B0star.G.X)
      (hz : z * modelLeviPoint dualParameter.val = modelLeviPoint dualParameter.val * z) :
      ∃ y : base k ⟶ B0star.M.X, modelLeviPoint y = z := by
    have hzTuple : ambientTo z ∈ Subgroup.centralizer
        ({TrialityOriginalDualCycleR51.dualTuple
          k (m - 1) GdualScheme (1 : Aut GdualScheme) psiGstar tAmbient} : Set _) := by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      simpa only [map_mul, hOriginalParameter] using congrArg ambientTo hz
    have hzLevi := TrialityOriginalDualCentralizerR51.original_full_centralizer_le
      k (m - 1) GdualScheme (1 : Aut GdualScheme) psiGstar
      hPsiGeometric tAmbient iPoint.range hOriginalGeometricCentralizer hzTuple
    obtain ⟨w, hw⟩ := hProductRange (ambientTo z) hzLevi
    refine ⟨leviFrom w, hAmbientInjective ?_⟩
    rw [hModelSquare, hLeviBack]
    exact hw

  -- The precise background clause is applied only AFTER the native original
  -- geometric-point factorization and SAME-parameter semisimplicity above.
  have hCentralizer : OriginalBDRDesignatedSourceR57.FullCentralizerInLevi
      B0star dualParameter :=
    hCentralizerCriterion inferInstance hp inferInstance dualParameter hSemisimple hGeometricFactor
  exact ⟨hSemisimple, hCentralizer⟩

end Feit.TrialityOriginalFullCentralizerR58
