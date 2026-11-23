import Feit.CarterOriginalSupportConditionalR15
import Feit.CarterRepresentativeDefectR15
import Feit.E7OriginalDiagonalTorusGeometryR55

/-! Populate the two original parabolic laws from the SAME root radical,
index-two subgroup, and nonsquare diagonal point. Actual root/fixed-point
identification and this point's membership in the root torus remain explicit.
No parabolic containment, supplement, or properness conclusion is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalParabolicGeometryR55
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open scoped IsMulCommutative

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem original_radical_le {p : ℕ} (hstruct : StructuralDomain C p)
    (hproduct : ReducedWordProductSignature C p) (hp2 : p.Coprime 2)
    (S : Subgroup G) (hindex : Nat.card (G ⧸ S) = 2) (J : Finset I) :
    C.radical b J ≤ S := by
  have hR := CarterOriginalSupportConditionalR15.radical_isPGroup
    C hstruct.2.2.2.2.1 (hproduct hstruct) J
  have hi : S.index = 2 := by
    simpa only [Subgroup.index_eq_card] using hindex
  intro z hz
  obtain ⟨u, hu⟩ := (hR.powEquiv hp2).surjective ⟨z, hz⟩
  have he : (u : G) ^ 2 = z := congrArg Subtype.val hu
  rw [← he]
  exact Subgroup.sq_mem_of_index_two hi (u : G)

open CentralQuotientFixedObstruction

theorem original_parabolic_supplement (S : Subgroup G)
    (hindex : Nat.card (G ⧸ S) = 2)
    {Gbar L : Type*} [Group Gbar] [CommGroup L]
    (Cbar : Subgroup Gbar) [Cbar.Normal] (Fbar : Gbar →* Gbar)
    (hfix : ∀ c ∈ Cbar, Fbar c = c) (hcentral : Cbar ≤ Subgroup.center Gbar)
    (f : L →* L) (mu : L →* Gbar) (hmu : Function.Injective mu)
    (hF : ∀ c, Fbar (mu c) = mu (f c))
    (eta : sourceFixed f →* targetFixed Cbar Fbar hfix)
    (hproject : ∀ a : sourceFixed f, ∀ c : L, c * c = (a : L) →
      QuotientGroup.mk' Cbar (mu c) = (eta a).val)
    (hroots : ∀ a : sourceFixed f, ∃ c : L, c * c = (a : L))
    (e : targetFixed Cbar Fbar hfix ≃* G)
    (hS : (fixedProjection Cbar Fbar hfix).range.map e.toMonoidHom = S)
    (a0 : sourceFixed f) (ha0 : ¬IsSquare a0)
    (hpoint : e (eta a0) ∈ D.T) (J : Finset I) :
    S ⊔ C.parabolic b J = ⊤ := by
  have hout : e (eta a0) ∉ S := by
    intro hm
    have hmap : e (eta a0) ∈ (fixedProjection Cbar Fbar hfix).range.map e.toMonoidHom := by
      rw [hS]
      exact hm
    have hfixed : eta a0 ∈ (fixedProjection Cbar Fbar hfix).range :=
      (Subgroup.mem_map_iff_mem e.injective).mp hmap
    exact ha0 ((E7OriginalDiagonalSquareGateR55.original_square_gate
      Cbar Fbar hfix hcentral f mu hmu hF eta hproject hroots a0).mp hfixed)
  have hi : S.index = 2 := by
    simpa only [Subgroup.index_eq_card] using hindex
  let Z := Subgroup.zpowers (e (eta a0))
  have hZ : Z ≤ C.parabolic b J :=
    Subgroup.zpowers_le.mpr (CarterRepresentativeDefectR15.torus_le_parabolic C J hpoint)
  let a : Z := ⟨e (eta a0), Subgroup.mem_zpowers _⟩
  apply top_unique
  intro g hg
  obtain ⟨s, hs, t, ht, hst⟩ :=
    E7OriginalDiagonalTorusGeometryR55.original_supplement S Z.subtype hi a hout g
  obtain ⟨u, hu⟩ := ht
  have htP : t ∈ C.parabolic b J := by
    rw [← hu]
    exact hZ u.property
  rw [← hst]
  exact (S ⊔ C.parabolic b J).mul_mem
    ((show S ≤ S ⊔ C.parabolic b J from le_sup_left) hs)
    ((show C.parabolic b J ≤ S ⊔ C.parabolic b J from le_sup_right) htP)

end Feit.E7A1D6OriginalParabolicGeometryR55
