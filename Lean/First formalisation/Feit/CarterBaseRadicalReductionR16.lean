import Feit.CarterLocalRootNormalizationR15
import Feit.InflatedCarterThetaR14

/-! Nested parabolic radicals factor through the actual larger Levi.
The ambient average reduces to the local radical on the SAME chosen-base
inflated coinduced carrier, for a representative inside that larger Levi.
No identification with the original-base induced carrier is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.CarterBaseRadicalReductionR16
open CarterSplitRootCarrierR14 RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D) (base : P.Base)

theorem radical_antitone (J K : Finset I) (hJK : J ⊆ K) :
    C.radical base K ≤ C.radical base J := by
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  apply le_iSup_of_le a
  exact le_iSup_of_le
    (show a ∈ {a | base.IsPos a ∧ a ∉ C.rootsIn J} from
      ⟨ha.1, fun hj => ha.2 (CarterLocalRootNormalizationR15.rootsIn_mono C hJK hj)⟩)
    le_rfl

theorem radical_le_parabolic (J K : Finset I) :
    C.radical base J ≤ C.parabolic base K := by
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  by_cases hk : a ∈ C.rootsIn K
  · have hroot : C.rootGroup a ≤ C.generatedRoots (C.rootsIn K) :=
      le_iSup_of_le a (le_iSup_of_le hk le_rfl)
    exact hroot.trans ((show C.generatedRoots (C.rootsIn K) ≤ C.levi K from
      le_sup_right).trans (show C.levi K ≤ C.parabolic base K from le_sup_left))
  · have hroot : C.rootGroup a ≤ C.radical base K :=
      le_iSup_of_le a (le_iSup_of_le
        (show a ∈ {a | base.IsPos a ∧ a ∉ C.rootsIn K} from ⟨ha.1, hk⟩) le_rfl)
    exact hroot.trans (show C.radical base K ≤ C.parabolic base K from le_sup_right)

theorem radical_factor (hgeo : LeviGeometry C) (J K : Finset I)
    (hJK : J ⊆ K) (hK : K ⊆ base.support) :
    ∀ x : C.radical base J, ∃ l : localRadical C base J K, ∃ r : C.radical base K,
      (x : G) = (l : G) * (r : G) := by
  intro x
  obtain ⟨l, r, hx⟩ := (hgeo.full base K hK).product
    ⟨x, radical_le_parabolic C base J K x.property⟩
  have hl : (l : G) ∈ C.radical base J := by
    have hm := (C.radical base J).mul_mem x.property
      ((C.radical base J).inv_mem (radical_antitone C base J K hJK r.property))
    rw [hx, mul_inv_cancel_right] at hm
    exact hm
  exact ⟨⟨l, ⟨hl, l.property⟩⟩, r, hx⟩

theorem radical_disjoint (hgeo : LeviGeometry C) (J K : Finset I)
    (hK : K ⊆ base.support) :
    localRadical C base J K ⊓ C.radical base K = ⊥ := by
  apply le_antisymm _ bot_le
  calc
    localRadical C base J K ⊓ C.radical base K ≤ C.levi K ⊓ C.radical base K :=
      inf_le_inf_right _ inf_le_right
    _ = ⊥ := (hgeo.full base K hK).disjoint

theorem conjugate_radical_le (hgeo : LeviGeometry C) (J K : Finset I)
    (hJK : J ⊆ K) (hK : K ⊆ base.support) (n : G) (hn : n ∈ C.levi K) :
    (C.radical base K).map (MulAut.conj n⁻¹).toMonoidHom ≤ C.radical base J := by
  have hnorm : C.levi K ≤ Subgroup.normalizer (C.radical base K) :=
    le_sup_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show C.radical base K ≤ C.levi K ⊔ C.radical base K from le_sup_right)).mp
        (hgeo.full base K hK).normal)
  have he : (C.radical base K).map (MulAut.conj n⁻¹).toMonoidHom = C.radical base K :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm ((C.levi K).inv_mem hn))
  rw [he]
  exact radical_antitone C base J K hJK

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

theorem theta_reduction (hgeo : LeviGeometry C) (J K : Finset I)
    (hJK : J ⊆ K) (hK : K ⊆ base.support) (n : G) (hn : n ∈ C.levi K)
    (f : G → V) (hf : ∀ r : C.radical base J, ∀ x, f ((r : G) * x) = f x) :
    theta (K := k) (C.radical base J) n f = theta (K := k) (localRadical C base J K) n f := by
  exact RadicalThetaReductionR14.theta_reduction
    (C.radical base K) (localRadical C base J K) (C.radical base J) (C.radical base J) n
    (radical_antitone C base J K hJK) inf_le_left
    (by simpa only [inf_comm] using radical_disjoint C base hgeo J K hK)
    (RadicalAverageProductCompositionR14.factor_reverse
      (localRadical C base J K) (C.radical base K) (C.radical base J)
      (radical_factor C base hgeo J K hJK hK))
    (conjugate_radical_le C base hgeo J K hJK hK n hn) f hf

theorem coind_theta_reduction (hgeo : LeviGeometry C) (J K : Finset I)
    (hJK : J ⊆ K) (hK : K ⊆ base.support) (n : G) (hn : n ∈ C.levi K)
    (ρ : Representation k (C.levi J) V)
    (f : Representation.coindV (C.parabolic base J).subtype
      (ρ.comp (hgeo.full base J (hJK.trans hK)).projection)) :
    theta (K := k) (C.radical base J) n f.val =
      theta (K := k) (localRadical C base J K) n f.val := by
  apply theta_reduction C base hgeo J K hJK hK n hn f.val
  let h := hgeo.full base J (hJK.trans hK)
  letI : ((C.radical base J).subgroupOf (C.parabolic base J)).Normal := h.normal
  exact InflatedCarterThetaR14.coind_left_invariant
    (C.parabolic base J) (C.levi J) (C.radical base J) le_sup_left le_sup_right
    h.disjoint h.product ρ f

end Feit.CarterBaseRadicalReductionR16
