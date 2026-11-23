import Feit.E7OrderFourOriginalCensusR46
import Feit.E7OrderFourOriginalSingleRestrictionsR46

/-! Exact character identity joining the original regular-embedding
singleton packets to the adjoint-parent restrictions. The compatibility
input is equality of the actual restricted trace functions along the
specified central maps. It is neither a series bijection nor a desired
matched conclusion. Packet uniqueness is derived from the original
component source, so the resulting equality identifies actual Irr values.
Applicability of this coherent regular/adjoint trace correspondence is a
separate cited-source obligation; label counts alone cannot supply it. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderFourOriginalSingleSeriesJoinR46
open E7OrderFourOriginalLabelsR46 E7D4OriginalSeriesCensusR45
open E7OrderFourOriginalCensusR46 E7A7OriginalFamilyR44 VirtualFiberProduct

variable (P : ComponentSource SplitLabel component)
  {N : Type} [Group N] (e : N ≃* P.M)
  (theta : SingleIndex → Irr N)
  (htrace : ∀ i m, P.character P.s (singleLabel i) (P.M.subtype m) = theta i (e.symm m))

include htrace in
theorem original_single_occurrence (i : SingleIndex) :
    Irr.LiesAbove P.M.subtype (pullbackIrr e.symm (theta i))
      (P.character P.s (singleLabel i)) := by
  classical
  let chi := pullbackIrr e.symm (theta i)
  have he : (P.character P.s (singleLabel i) : P.H → ℂ) ∘ P.M.subtype =
      (chi : P.M → ℂ) := by
    funext m
    simpa only [chi,Function.comp_apply,pullbackIrr_apply] using htrace i m
  have hv : VirtualCharacter.character (Finsupp.single chi (1 : ℤ)) = (chi : P.M → ℂ) := by
    rw [VirtualCharacter.character_single]
    simp only [Int.cast_one,one_mul]
  unfold Irr.LiesAbove
  rw [he]
  change characterInnerProduct (chi : P.M → ℂ) (chi : P.M → ℂ) ≠ 0
  have hp := VirtualCharacter.coefficient_eq_pairing (Finsupp.single chi (1 : ℤ)) chi
  rw [hv] at hp
  simpa only [Finsupp.single_eq_same,Int.cast_one] using
    (hp.trans_ne (by simp : ((Finsupp.single chi (1 : ℤ)) chi : ℂ) ≠ 0))

include htrace in
theorem original_single_series :
    originalSeries e (singleSeries P) = Set.range theta := by
  classical
  ext chi
  constructor
  · rintro ⟨i,hi⟩
    have hc : Nat.card (P.Packet (singleLabel i)) = 1 := by
      rw [P.packet_card component_involutive,if_neg (single_moved i)]
    obtain ⟨chosen,hchosen⟩ := Nat.card_eq_one_iff_exists.mp hc
    have he : (⟨pullbackIrr e.symm chi,hi⟩ : P.Packet (singleLabel i)) =
        ⟨pullbackIrr e.symm (theta i),original_single_occurrence P e theta htrace i⟩ :=
      (hchosen _).trans (hchosen _).symm
    have hv := congrArg Subtype.val he
    refine ⟨i,?_⟩
    apply Irr.ext
    intro n
    have hh := congrArg (fun rho : Irr P.M => rho (e n)) hv
    simpa only [pullbackIrr_apply,e.symm_apply_apply] using hh.symm
  · rintro ⟨i,rfl⟩
    exact ⟨i,original_single_occurrence P e theta htrace i⟩

include htrace in
theorem original_single_exhaustion (chi : Irr N)
    (hchi : chi ∈ originalSeries e (singleSeries P)) : ∃ i, chi = theta i := by
  rw [original_single_series P e theta htrace] at hchi
  obtain ⟨i,hi⟩ := hchi
  exact ⟨i,hi.symm⟩

variable {D : Type} [Group D] (S : Subgroup D)
  (J : SplitLabel → Irr D) (pi : N →* S) (hpi : Function.Surjective pi)
  (rho : SingleIndex → OrdinaryIrreducibleCharacter S)
  (hrho : ∀ i, (rho i).character = (J (singleLabel i) : D → ℂ) ∘ S.subtype)
  (hcompat : ∀ i m, P.character P.s (singleLabel i) (P.M.subtype m) =
    J (singleLabel i) (pi (e.symm m)))

include hrho hcompat in
/-- The exact regular/adjoint trace compatibility identifies the SAME
twenty cover-inflated restrictions with the complementary original set. -/
theorem original_adjoint_single_series :
    originalSeries e (singleSeries P) =
      Set.range (fun i => Irr.ofOrdinary ((rho i).pullback pi hpi)) := by
  apply original_single_series P e
  intro i m
  exact (hcompat i m).trans (congrFun (hrho i) (pi (e.symm m))).symm

end Feit.E7OrderFourOriginalSingleSeriesJoinR46
