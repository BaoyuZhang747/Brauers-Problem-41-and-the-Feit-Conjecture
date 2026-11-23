import Feit.CarterSplitRootCarrierR14

/-! Restrict each right translate of a SAME chosen-base induced function to the
larger Levi. Its local equivariance is derived from equality of the actual
local and ambient Levi projections, not assumed as a carrier identification. -/
noncomputable section
open scoped Classical
namespace Feit.CarterBaseCoinducedRestrictionR16
open CarterSplitRootCarrierR14 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D) (base : P.Base)
  (hgeo : LeviGeometry C) (J K : Finset I)
  (hJK : J ⊆ K) (hK : K ⊆ base.support)

theorem projection_compat (x : localParabolic C base J K) :
    (hgeo.full base J (hJK.trans hK)).projection
      (Subgroup.inclusion (show localParabolic C base J K ≤ C.parabolic base J from
        sup_le le_sup_left (inf_le_left.trans le_sup_right)) x) =
      (hgeo.local_split base J K hJK hK).projection x := by
  let hs := hgeo.local_split base J K hJK hK
  let hf := hgeo.full base J (hJK.trans hK)
  letI : ((localRadical C base J K).subgroupOf (localParabolic C base J K)).Normal := hs.normal
  letI : ((C.radical base J).subgroupOf (C.parabolic base J)).Normal := hf.normal
  have hinc : localParabolic C base J K ≤ C.parabolic base J :=
    sup_le le_sup_left (inf_le_left.trans le_sup_right)
  exact projection_natural (localParabolic C base J K) (C.levi J) (localRadical C base J K)
    le_sup_left le_sup_right hs.disjoint hs.product
    (C.parabolic base J) (C.levi J) (C.radical base J)
    le_sup_left le_sup_right hf.disjoint hf.product (MonoidHom.id G)
    (fun _ hx => hinc hx)
    (fun _ hx => hx) (fun _ hx => hx.1) x

variable (a : I) (hA : insert a J ⊆ base.support)
  {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (ρ : Representation k (C.levi J) V)

theorem restrict_mem (f : Representation.coindV (C.parabolic base J).subtype
      (ρ.comp (hgeo.full base J ((Finset.subset_insert a J).trans hA)).projection))
    (x : G) : (fun y : C.levi (insert a J) => f.val ((y : G) * x)) ∈
      Representation.coindV ((localParabolic C base J (insert a J)).subgroupOf
        (C.levi (insert a J))).subtype
        (ρ.comp ((hgeo.local_split base J (insert a J) (Finset.subset_insert a J) hA).projection.comp
          (localInclusion C base J (insert a J)))) := by
  intro p l
  let p0 := localInclusion C base J (insert a J) p
  let pf : C.parabolic base J := Subgroup.inclusion
    (show localParabolic C base J (insert a J) ≤ C.parabolic base J from
      sup_le le_sup_left (inf_le_left.trans le_sup_right)) p0
  have h := f.property pf ((l : G) * x)
  change f.val ((((p : C.levi (insert a J)) : G) * (l : G)) * x) =
    ρ ((hgeo.local_split base J (insert a J) (Finset.subset_insert a J) hA).projection p0)
      (f.val ((l : G) * x))
  change f.val (((p : C.levi (insert a J)) : G) * ((l : G) * x)) =
    ρ ((hgeo.full base J ((Finset.subset_insert a J).trans hA)).projection pf)
      (f.val ((l : G) * x)) at h
  have hp := projection_compat C base hgeo J (insert a J) (Finset.subset_insert a J) hA p0
  change (hgeo.full base J ((Finset.subset_insert a J).trans hA)).projection pf = _ at hp
  rw [hp] at h
  simpa only [mul_assoc] using h

def restrict (x : G) :
    Representation.coindV (C.parabolic base J).subtype
      (ρ.comp (hgeo.full base J ((Finset.subset_insert a J).trans hA)).projection) →ₗ[k]
      Representation.coindV ((localParabolic C base J (insert a J)).subgroupOf
        (C.levi (insert a J))).subtype
        (ρ.comp ((hgeo.local_split base J (insert a J) (Finset.subset_insert a J) hA).projection.comp
          (localInclusion C base J (insert a J)))) where
  toFun f := ⟨fun y => f.val ((y : G) * x), restrict_mem C base hgeo J a hA ρ f x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_apply (x : G)
    (f : Representation.coindV (C.parabolic base J).subtype
      (ρ.comp (hgeo.full base J ((Finset.subset_insert a J).trans hA)).projection))
    (y : C.levi (insert a J)) :
    (restrict C base hgeo J a hA ρ x f).val y = f.val ((y : G) * x) := rfl

end Feit.CarterBaseCoinducedRestrictionR16
