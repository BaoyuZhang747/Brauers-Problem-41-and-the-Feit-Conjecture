import Feit.CarterOffGammaExactReverseR24

/-! Count the actual reduced subgroup and evaluate its literal finite sum at
every lift of the same original Weyl element. The torus defect applies the same
source matrix on both sides of full-to-reduced averaging. No prescribed count,
unitary source matrix, or multiplicative representative section is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterReducedRawValueR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open RadicalAverageTranslationR14 CarterRepresentativeDefectR15

variable {G : Type*} [Group G] [Fintype G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

def rawSum (H : Subgroup G) (m : G) : Module.End ℂ (G → V) where
  toFun f x := ∑ a : H, f (m⁻¹ * (a : G) * x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

theorem rawSum_eq_card_smul_theta (H : Subgroup G) (m : G) :
    rawSum (V := V) H m = (Nat.card H : ℂ) • theta (K := ℂ) H m := by
  have hc : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply LinearMap.ext
  intro f
  funext x
  change (∑ a : H, f (m⁻¹ * (a : G) * x)) =
    (Nat.card H : ℂ) • theta (K := ℂ) H m f x
  rw [theta_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem inversion_inverse_le_radical (hproduct : ReducedWordProduct C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K) :
    C.inversionU w⁻¹ ≤ C.radical b K := by
  have hwi : C.imageSimple w⁻¹ K = J := by
    rw [← hw]
    exact CarterLongestConjugationR15.imageSimple_inv C w J
  rw [CarterInversionGeneratedR15.inversion_eq_generated C hproduct]
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  have hn : a ∉ C.rootsIn K := by
    intro hs
    exact ha.2 (CarterPositiveSubsystemTransportR15.isPos_act_of_mem_rootsIn
      C K J hK hJ w⁻¹ hwi a ha.1 hs)
  exact le_iSup_of_le a (le_iSup_of_le
    (show a ∈ {a | b.IsPos a ∧ a ∉ C.rootsIn K} from ⟨ha.1, hn⟩) le_rfl)

theorem reducedU_eq_inversion (hproduct : ReducedWordProduct C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K) :
    C.reducedU K w = C.inversionU w⁻¹ :=
  inf_eq_right.mpr (inversion_inverse_le_radical C hproduct J K hJ hK w hw)

theorem reducedU_card {F : Type*} [Field F] [Fintype F]
    (pin : SplitFieldPinning C F) (hproduct : ReducedWordProduct C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K) :
    Nat.card (C.reducedU K w) = Fintype.card F ^ C.coxeter.length w := by
  rw [reducedU_eq_inversion C hproduct J K hJ hK w hw,
    CarterOriginalIndexR15.inversion_card C pin hproduct, C.coxeter.length_inv]

theorem full_to_reduced_lift (hG1 : FullToReducedGeometry C)
    (hgeo : StandardLeviSplits C) (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) :
    theta (K := ℂ) (C.radical b K) (m : G) f.val =
      theta (K := ℂ) (C.reducedU K w) (m : G) f.val := by
  obtain ⟨t, ht⟩ := exists_torus_factor C m w hm
  let p0 : C.parabolic b J := Subgroup.inclusion (torus_le_parabolic C J) t
  have hmp : (m : G) = C.representative w * (p0 : G) := ht
  have hc := CarterOriginalAveragesR15.full_to_reduced C hG1 hgeo J K hJ hK w hw rho f
  funext x
  have hleft := CarterRepresentativeChangeR14.theta_right_source
    (C.parabolic b J) (standardInflated C hgeo J hJ rho)
    (C.radical b K) (C.representative w) p0 f x
  have hright := CarterRepresentativeChangeR14.theta_right_source
    (C.parabolic b J) (standardInflated C hgeo J hJ rho)
    (C.reducedU K w) (C.representative w) p0 f x
  calc
    _ = standardInflated C hgeo J hJ rho p0⁻¹
        (theta (K := ℂ) (C.radical b K) (C.representative w) f.val x) := by
      rw [hmp]
      exact hleft
    _ = standardInflated C hgeo J hJ rho p0⁻¹
        (theta (K := ℂ) (C.reducedU K w) (C.representative w) f.val x) :=
      congrArg (fun g : G → Fin d → ℂ => standardInflated C hgeo J hJ rho p0⁻¹ (g x)) hc
    _ = _ := by
      rw [hmp]
      exact hright.symm

theorem rawSum_reduced_value {F : Type*} [Field F] [Fintype F]
    (pin : SplitFieldPinning C F) (hproduct : ReducedWordProduct C)
    (hG1 : FullToReducedGeometry C) (hgeo : StandardLeviSplits C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (hw : C.imageSimple w J = K) (m : D.N)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (f : standardInducedSpace C hgeo J hJ rho) :
    rawSum (C.reducedU K w) (m : G) f.val =
      ((Fintype.card F ^ C.coxeter.length w : ℕ) : ℂ) •
        theta (K := ℂ) (C.radical b K) (m : G) f.val := by
  rw [rawSum_eq_card_smul_theta, LinearMap.smul_apply,
    reducedU_card C pin hproduct J K hJ hK w hw,
    ← full_to_reduced_lift C hG1 hgeo J K hJ hK w hw m hm rho f]

end Feit.CarterReducedRawValueR25
