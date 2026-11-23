import Feit.CarterFieldRestrictionsR14
import Feit.InflatedInducedTransportR14

/-! The original rank-one induction under the original field automorphism.
The same Levi representation is pulled through the inverse restricted map;
its actual inducing character is derived by the proved inflation transport. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} {C : RootCoordinates P b D}
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  {d : ℕ}

theorem unequalRankOneDegrees_iff (hgeo : LeviGeometry C) (base : P.Base)
    (J : Finset I) (a : I) (hK : insert a J ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    unequalRankOneDegrees C hgeo base J a hK ρ ↔
      InducedConstituentTransportR14.UnequalDegreeConstituents
        (rankOneCharacter C hgeo base J a hK ρ) := by
  constructor
  · rintro ⟨χ, ψ, _, hχ, hψ, hdeg⟩
    exact ⟨χ, ψ, hdeg, hχ, hψ⟩
  · rintro ⟨χ, ψ, hdeg, hχ, hψ⟩
    refine ⟨χ, ψ, ?_, hχ, hψ, hdeg⟩
    intro he
    exact hdeg (congrArg Irr.degree he)

namespace FieldAction
variable (F : FieldAction C pin)

def fieldRho (J : Finset I) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Representation ℂ (C.levi J) (Fin d → ℂ) :=
  ρ.comp (F.phiLevi J).symm.toMonoidHom

theorem localInflated_character (hgeo : LeviGeometry C) (base : P.Base)
    (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
    (p : localParabolic C base J K) :
    (F.fieldRho J ρ).character
      ((hgeo.local_split base J K hJK hK).projection (F.phiLocalParabolic base J K p)) =
    ρ.character ((hgeo.local_split base J K hJK hK).projection p) := by
  let h := hgeo.local_split base J K hJK hK
  letI : ((localRadical C base J K).subgroupOf (localParabolic C base J K)).Normal := h.normal
  exact InflatedInducedTransportR14.inflated_character F.phi
    (localParabolic C base J K) (C.levi J) (localRadical C base J K)
    le_sup_left le_sup_right h.disjoint h.product
    (localParabolic C base J K) (C.levi J) (localRadical C base J K)
    le_sup_left le_sup_right h.disjoint h.product
    (F.localParabolic_mem_iff base J K) (F.levi_mem_iff J)
    (fun x hx => (F.stable_mem_iff _ (F.localRadical_map base J K) x).mpr hx) ρ p

theorem rankOneCharacter_phi (hgeo : LeviGeometry C) (base : P.Base)
    (J : Finset I) (a : I) (hK : insert a J ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (g : C.levi (insert a J)) :
    rankOneCharacter C hgeo base J a hK (F.fieldRho J ρ)
      (F.phiLevi (insert a J) g) = rankOneCharacter C hgeo base J a hK ρ g := by
  let K := insert a J
  let A := (localParabolic C base J K).subgroupOf (C.levi K)
  let ψ : A → ℂ := fun x => (F.fieldRho J ρ).character
    ((hgeo.local_split base J K (Finset.subset_insert a J) hK).projection
      (localInclusion C base J K x))
  have hψ : (fun x : A => ψ (F.phiLocalSubgroup base J K x)) =
      fun x => ρ.character
        ((hgeo.local_split base J K (Finset.subset_insert a J) hK).projection
          (localInclusion C base J K x)) := by
    funext x
    dsimp only [ψ]
    rw [F.phiLocalSubgroup_inclusion]
    exact F.localInflated_character hgeo base J K (Finset.subset_insert a J) hK ρ
      (localInclusion C base J K x)
  have ht := InductionTransport.induced (F.phiLevi K) A A
    (F.localSubgroup_mem_iff base J K) ψ g
  change inducedCharacterFunction A (fun x => ψ (F.phiLocalSubgroup base J K x)) g =
    inducedCharacterFunction A ψ (F.phiLevi K g) at ht
  rw [hψ] at ht
  exact ht.symm

theorem rankOneCharacter_pullback (hgeo : LeviGeometry C) (base : P.Base)
    (J : Finset I) (a : I) (hK : insert a J ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    rankOneCharacter C hgeo base J a hK (F.fieldRho J ρ) =
      fun g => rankOneCharacter C hgeo base J a hK ρ ((F.phiLevi (insert a J)).symm g) := by
  funext g
  simpa only [MulEquiv.apply_symm_apply] using
    F.rankOneCharacter_phi hgeo base J a hK ρ ((F.phiLevi (insert a J)).symm g)

theorem unequalRankOneDegrees_field_iff (hgeo : LeviGeometry C) (base : P.Base)
    (J : Finset I) (a : I) (hK : insert a J ⊆ base.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    unequalRankOneDegrees C hgeo base J a hK (F.fieldRho J ρ) ↔
      unequalRankOneDegrees C hgeo base J a hK ρ := by
  rw [unequalRankOneDegrees_iff hgeo base J a hK (F.fieldRho J ρ),
    unequalRankOneDegrees_iff hgeo base J a hK ρ, F.rankOneCharacter_pullback]
  exact InducedConstituentTransportR14.unequal_comp_equiv (F.phiLevi (insert a J)).symm _

end FieldAction
end Feit.CarterSplitRootCarrierR14
