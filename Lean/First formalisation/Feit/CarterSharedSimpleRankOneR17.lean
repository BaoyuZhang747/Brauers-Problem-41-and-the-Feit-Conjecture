import Feit.CarterSharedSimpleLocalGeometryR17

/-! The actual local projection and induced rank-one character are unchanged
when two bases share the simple roots of the larger Levi. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSharedSimpleRankOneR17
open CarterSplitRootCarrierR14 CarterSharedSimpleLocalGeometryR17

section SplitComparison
variable {G : Type*} [Group G]

theorem projection_eq_of_radical_eq (L U V : Subgroup G) (hUV : U = V)
    (h : LeviSplit L U) (h' : LeviSplit L V) (x : G)
    (hx : x ∈ L ⊔ U) (hx' : x ∈ L ⊔ V) :
    h.projection ⟨x, hx⟩ = h'.projection ⟨x, hx'⟩ := by
  subst V
  rfl

theorem induced_projection_eq_of_radical_eq [Fintype G]
    (L H U V : Subgroup G) (hUV : U = V)
    (h : LeviSplit L U) (h' : LeviSplit L V) {d : ℕ}
    (rho : Representation ℂ L (Fin d → ℂ)) :
    inducedCharacterFunction ((L ⊔ U).subgroupOf H)
      (fun x => rho.character (h.projection ⟨x.val.val, x.property⟩)) =
    inducedCharacterFunction ((L ⊔ V).subgroupOf H)
      (fun x => rho.character (h'.projection ⟨x.val.val, x.property⟩)) := by
  subst V
  rfl
end SplitComparison

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem local_projection_eq_of_shared_support (hgeo : LeviGeometry C) (base : P.Base)
    (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ b.support)
    (hbase : K ⊆ base.support) (x : G)
    (hx : x ∈ localParabolic C base J K) (hx' : x ∈ localParabolic C b J K) :
    (hgeo.local_split base J K hJK hbase).projection ⟨x, hx⟩ =
      (hgeo.local_split b J K hJK hK).projection ⟨x, hx'⟩ := by
  exact projection_eq_of_radical_eq (C.levi J)
    (localRadical C base J K) (localRadical C b J K)
    (localRadical_eq_of_shared_support C hgeo base J K hJK hK hbase)
    (hgeo.local_split base J K hJK hbase) (hgeo.local_split b J K hJK hK) x hx hx'

theorem rankOneCharacter_eq_of_shared_support (hgeo : LeviGeometry C) (base : P.Base)
    (J : Finset I) (a : I) (hK : insert a J ⊆ b.support)
    (hbase : insert a J ⊆ base.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    rankOneCharacter C hgeo base J a hbase rho =
      rankOneCharacter C hgeo b J a hK rho := by
  exact induced_projection_eq_of_radical_eq (C.levi J) (C.levi (insert a J))
    (localRadical C base J (insert a J)) (localRadical C b J (insert a J))
    (localRadical_eq_of_shared_support C hgeo base J (insert a J)
      (Finset.subset_insert a J) hK hbase)
    (hgeo.local_split base J (insert a J) (Finset.subset_insert a J) hbase)
    (hgeo.local_split b J (insert a J) (Finset.subset_insert a J) hK) rho

theorem unequalRankOneDegrees_iff_of_shared_support (hgeo : LeviGeometry C)
    (base : P.Base) (J : Finset I) (a : I) (hK : insert a J ⊆ b.support)
    (hbase : insert a J ⊆ base.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    unequalRankOneDegrees C hgeo base J a hbase rho ↔
      unequalRankOneDegrees C hgeo b J a hK rho := by
  unfold unequalRankOneDegrees
  rw [rankOneCharacter_eq_of_shared_support C hgeo base J a hK hbase rho]

end Feit.CarterSharedSimpleRankOneR17
