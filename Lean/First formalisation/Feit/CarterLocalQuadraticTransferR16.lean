import Feit.CarterLocalCoefficientR16
import Feit.CarterLocalCoinducedRestrictionR16
import Feit.CarterNestedRadicalReductionR16
import Feit.RadicalThetaSubgroupRestrictionR16

/-! The literal local coefficient average intertwines every restriction of
an ambient induced function. A local quadratic therefore holds on the same
ambient operator, without a tower equivalence or a supplied relation match. -/
noncomputable section
open scoped Classical
namespace Feit.CarterLocalQuadraticTransferR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (J : Finset I) (a : I)
  (hK : insert a J ⊆ b.support) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))

local notation "hJ0" => (fun _ hi => hK (Finset.mem_insert_of_mem hi))
local notation "CP" => inducedSpace C hgeo J hJ0 ρ
local notation "LP" => Representation.coindV
  (Subgroup.subtype (Subgroup.subgroupOf (localParabolic C b J (insert a J))
    (C.levi (insert a J))))
  (CarterLocalCoefficientR16.inflated C hgeo J a hK ρ)

def restriction (x : G) : CP →ₗ[ℂ] LP where
  toFun f := ⟨fun y => f.val ((y : G) * x), by
    rw [CarterLocalCoefficientR16.inflated_eq]
    exact CarterLocalCoinducedRestrictionR16.restrict_mem C hgeo J a hK ρ f x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restriction_one (x : G) (f : CP) :
    (restriction C hgeo J a hK ρ x f).val 1 = f.val x := by
  change f.val ((1 : G) * x) = f.val x
  rw [one_mul]

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (w : D.W) (hpair : pairStabilizes C J ρ w)
  (hnH : C.representative w ∈ C.levi (insert a J))
  (S : (Module.End ℂ (Fin d → ℂ))ˣ)
  (hS : ∀ (l : C.levi J) (v : Fin d → ℂ), (S : Module.End ℂ (Fin d → ℂ))
    (ρ (inverseLeviAction (C.levi J) (C.representative w)
      (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot J ρ w hpair) l) v) =
      ρ l ((S : Module.End ℂ (Fin d → ℂ)) v))

def ambient : Representation.IntertwiningMap
    (Representation.coind (C.parabolic b J).subtype (inflated C hgeo J hJ0 ρ))
    (Representation.coind (C.parabolic b J).subtype (inflated C hgeo J hJ0 ρ)) := by
  let h := hgeo.full b J hJ0
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  exact coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right h.disjoint h.product ρ (C.representative w)
    (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot J ρ w hpair)
    (S : Module.End ℂ (Fin d → ℂ)) hS

local notation "A0" => ambient C hgeo J a hK ρ hBN hroot w hpair S hS
local notation "B0" => CarterLocalCoefficientR16.operator C hgeo J a hK ρ
  hBN hroot w hpair hnH S hS

theorem restriction_intertwines (x : G) (f : CP) :
    restriction C hgeo J a hK ρ x (A0 f) =
      B0 (restriction C hgeo J a hK ρ x f) := by
  apply Subtype.ext
  funext l
  change (S : Module.End ℂ (Fin d → ℂ))
    (RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b J)
      (C.representative w) f.val ((l : G) * x)) =
    (S : Module.End ℂ (Fin d → ℂ))
      (RadicalAverageTranslationR14.theta (K := ℂ)
        ((localRadical C b J (insert a J)).subgroupOf (C.levi (insert a J)))
        (⟨C.representative w, hnH⟩ : C.levi (insert a J))
        (fun y => f.val ((y : G) * x)) l)
  have hs := RadicalThetaSubgroupRestrictionR16.theta_subgroup_restrict
    (k := ℂ) (localRadical C b J (insert a J)) (C.levi (insert a J)) inf_le_right
    (⟨C.representative w, hnH⟩ : C.levi (insert a J)) f.val x l
  have hr := CarterNestedRadicalReductionR16.original_coind_theta_reduction C hgeo J
    (insert a J) (Finset.subset_insert a J) hK (C.representative w) hnH ρ f
  exact congrArg (fun v => (S : Module.End ℂ (Fin d → ℂ)) v)
    ((congrFun hr ((l : G) * x)).trans hs.symm)

theorem quadratic_transfer (c q : ℂ)
    (hlocal : (c • (B0).toLinearMap) * (c • (B0).toLinearMap) =
      (q - 1) • (c • (B0).toLinearMap) + q • (1 : Module.End ℂ LP)) :
    (c • (A0).toLinearMap) * (c • (A0).toLinearMap) =
      (q - 1) • (c • (A0).toLinearMap) + q • (1 : Module.End ℂ CP) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  let R := restriction C hgeo J a hK ρ x
  have hR (v : CP) : R (c • A0 v) = c • B0 (R v) := by
    rw [map_smul]
    exact congrArg (fun z => c • z)
      (restriction_intertwines C hgeo J a hK ρ hBN hroot w hpair hnH S hS x v)
  have hR2 : R (((c • (A0).toLinearMap) * (c • (A0).toLinearMap)) f) =
      ((c • (B0).toLinearMap) * (c • (B0).toLinearMap)) (R f) := by
    change R (c • A0 (c • A0 f)) = c • B0 (c • B0 (R f))
    rw [hR, hR]
  have he : R (((c • (A0).toLinearMap) * (c • (A0).toLinearMap)) f) =
      R (((q - 1) • (c • (A0).toLinearMap) + q • (1 : Module.End ℂ CP)) f) := by
    rw [hR2, hlocal]
    change (q - 1) • (c • B0 (R f)) + q • R f =
      R ((q - 1) • (c • A0 f) + q • f)
    rw [map_add, map_smul, hR, map_smul]
  have hv := congrArg (fun z : LP => z.val 1) he
  simpa only [R, restriction_one] using hv

end Feit.CarterLocalQuadraticTransferR16
