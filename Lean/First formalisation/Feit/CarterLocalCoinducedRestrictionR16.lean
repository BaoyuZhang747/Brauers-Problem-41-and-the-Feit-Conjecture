import Feit.CarterLocalRankOneRepresentationR16

/-! Restrict each right translate of an original induced function to the
larger Levi. Its local equivariance is derived from equality of the actual
local and ambient Levi projections, not assumed as a carrier identification. -/
noncomputable section
open scoped Classical
namespace Feit.CarterLocalCoinducedRestrictionR16
open CarterSplitRootCarrierR14 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (J K : Finset I)
  (hJK : J ⊆ K) (hK : K ⊆ b.support)

theorem projection_compat (x : localParabolic C b J K) :
    (hgeo.full b J (hJK.trans hK)).projection
      (Subgroup.inclusion (show localParabolic C b J K ≤ C.parabolic b J from
        sup_le le_sup_left (inf_le_left.trans le_sup_right)) x) =
      (hgeo.local_split b J K hJK hK).projection x := by
  let hs := hgeo.local_split b J K hJK hK
  let hf := hgeo.full b J (hJK.trans hK)
  letI : ((localRadical C b J K).subgroupOf (localParabolic C b J K)).Normal := hs.normal
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := hf.normal
  have hinc : localParabolic C b J K ≤ C.parabolic b J :=
    sup_le le_sup_left (inf_le_left.trans le_sup_right)
  exact projection_natural (localParabolic C b J K) (C.levi J) (localRadical C b J K)
    le_sup_left le_sup_right hs.disjoint hs.product
    (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right hf.disjoint hf.product (MonoidHom.id G)
    (fun _ hx => hinc hx)
    (fun _ hx => hx) (fun _ hx => hx.1) x

variable (a : I) (hA : insert a J ⊆ b.support) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))

theorem restrict_mem (f : inducedSpace C hgeo J ((Finset.subset_insert a J).trans hA) ρ)
    (x : G) : (fun y : C.levi (insert a J) => f.val ((y : G) * x)) ∈
      Representation.coindV ((localParabolic C b J (insert a J)).subgroupOf
        (C.levi (insert a J))).subtype
        (CarterLocalRankOneRepresentationR16.localInflated C hgeo J a hA ρ) := by
  intro p l
  let p0 := localInclusion C b J (insert a J) p
  let pf : C.parabolic b J := Subgroup.inclusion
    (show localParabolic C b J (insert a J) ≤ C.parabolic b J from
      sup_le le_sup_left (inf_le_left.trans le_sup_right)) p0
  have h := f.property pf ((l : G) * x)
  change f.val ((((p : C.levi (insert a J)) : G) * (l : G)) * x) =
    ρ ((hgeo.local_split b J (insert a J) (Finset.subset_insert a J) hA).projection p0)
      (f.val ((l : G) * x))
  change f.val (((p : C.levi (insert a J)) : G) * ((l : G) * x)) =
    ρ ((hgeo.full b J ((Finset.subset_insert a J).trans hA)).projection pf)
      (f.val ((l : G) * x)) at h
  have hp := projection_compat C hgeo J (insert a J) (Finset.subset_insert a J) hA p0
  change (hgeo.full b J ((Finset.subset_insert a J).trans hA)).projection pf = _ at hp
  rw [hp] at h
  simpa only [mul_assoc] using h

def restrict (x : G) :
    inducedSpace C hgeo J ((Finset.subset_insert a J).trans hA) ρ →ₗ[ℂ]
      Representation.coindV ((localParabolic C b J (insert a J)).subgroupOf
        (C.levi (insert a J))).subtype
        (CarterLocalRankOneRepresentationR16.localInflated C hgeo J a hA ρ) where
  toFun f := ⟨fun y => f.val ((y : G) * x), restrict_mem C hgeo J a hA ρ f x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_apply (x : G)
    (f : inducedSpace C hgeo J ((Finset.subset_insert a J).trans hA) ρ)
    (y : C.levi (insert a J)) :
    (restrict C hgeo J a hA ρ x f).val y = f.val ((y : G) * x) := rfl

end Feit.CarterLocalCoinducedRestrictionR16
