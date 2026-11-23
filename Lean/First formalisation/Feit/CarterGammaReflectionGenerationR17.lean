import Feit.CarterGammaPositiveDescentR17
import Feit.CarterGammaWeylCovarianceR17

/-! The actual extreme Gamma reflections generate every original Gamma
reflection. A finite minimum counterexample for the positive functional
is lowered by an extreme reflection, and actual Weyl conjugation closes
the induction. No reflection-generation premise is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaReflectionGenerationR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWeylCovarianceR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

def generatorSubgroup (T : Finset (X ⧸ C.rootSpan J)) : Subgroup D.W :=
  Subgroup.closure {w | ∃ q ∈ T, ∃ hq : q ∈ relativeGamma C hgeo longest J rho,
    w = chosenWeyl C hBN hroot hgeo longest J rho q hq}

theorem generator_mem (T : Finset (X ⧸ C.rootSpan J)) (q : X ⧸ C.rootSpan J)
    (hqT : q ∈ T) (hq : q ∈ relativeGamma C hgeo longest J rho) :
    chosenWeyl C hBN hroot hgeo longest J rho q hq ∈
      generatorSubgroup C hBN hroot hgeo longest J rho T :=
  Subgroup.subset_closure ⟨q, hqT, hq, rfl⟩

include hJ in
theorem positive_mem (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)
    (f : (X ⧸ C.rootSpan J) →ₗ[ℚ] ℚ)
    (hf : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, 0 < f q)
    (r : X ⧸ C.rootSpan J) (hr : r ∈ positiveRelativeGamma C hgeo longest J rho)
    (hrall : r ∈ relativeGamma C hgeo longest J rho) :
    chosenWeyl C hBN hroot hgeo longest J rho r hrall ∈
      generatorSubgroup C hBN hroot hgeo longest J rho T := by
  let H := generatorSubgroup C hBN hroot hgeo longest J rho T
  have hfin : (positiveRelativeGamma C hgeo longest J rho).Finite :=
    (Set.toFinite {a | a ∈ Gamma C hgeo longest J rho ∧ b.IsPos a}).image (relativeRoot C J)
  let S := hfin.toFinset
  let bad := S.filter (fun x => ∃ hx : x ∈ relativeGamma C hgeo longest J rho,
    chosenWeyl C hBN hroot hgeo longest J rho x hx ∉ H)
  by_contra hn
  have hbad : bad.Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hr, hrall, hn⟩⟩
  obtain ⟨x, hx, hmin⟩ := bad.exists_min_image f hbad
  obtain ⟨hxS, hxall, hxnot⟩ := Finset.mem_filter.mp hx
  have hxpos : x ∈ positiveRelativeGamma C hgeo longest J rho := hfin.mem_toFinset.mp hxS
  have hoff : ∀ q ∈ T, ¬ ∃ s : ℚ, 0 < s ∧ x = s • q := by
    intro q hqT
    rintro ⟨s, hs, he⟩
    have heq := chosenWeyl_eq_of_span_eq C hBN hroot hgeo longest J hJ rho
      x q hxall (hT q hqT) (by
        rw [he, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (ne_of_gt hs))])
    apply hxnot
    rw [heq]
    exact generator_mem C hBN hroot hgeo longest J rho T q hqT (hT q hqT)
  obtain ⟨q, hypos, hlt⟩ := CarterGammaPositiveDescentR17.exists_lower_positive
    C hBN hroot hgeo longest J rho hJ T hT hext f hf x hxpos (hgen x hxpos) hoff
  let y := action C hBN hroot hgeo longest J rho q (hT q q.property) x
  have hyall : y ∈ relativeGamma C hgeo longest J rho := by
    obtain ⟨a, ha, he⟩ := hypos
    exact ⟨a, ha.1, he⟩
  have hqmem : chosenWeyl C hBN hroot hgeo longest J rho q (hT q q.property) ∈ H :=
    generator_mem C hBN hroot hgeo longest J rho T q q.property (hT q q.property)
  have hynot : chosenWeyl C hBN hroot hgeo longest J rho y hyall ∉ H := by
    intro hyes
    have he := chosenWeyl_conjugate C hBN hroot hgeo longest J hJ rho x hxall
      (chosenWeyl C hBN hroot hgeo longest J rho q (hT q q.property))
      (chosen_pair C hBN hroot hgeo longest J rho q (hT q q.property))
    change chosenWeyl C hBN hroot hgeo longest J rho y hyall = _ at he
    have hm := H.mul_mem (H.mul_mem (H.inv_mem hqmem) hyes) hqmem
    rw [he] at hm
    apply hxnot
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hm
  have hybad : y ∈ bad :=
    Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hypos, hyall, hynot⟩
  exact (not_lt_of_ge (hmin y hybad)) hlt

include hJ in
theorem all_mem (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)
    (r : X ⧸ C.rootSpan J) (hr : r ∈ relativeGamma C hgeo longest J rho) :
    chosenWeyl C hBN hroot hgeo longest J rho r hr ∈
      generatorSubgroup C hBN hroot hgeo longest J rho T := by
  obtain ⟨f, hf⟩ := CarterGammaExtremeRayR17.exists_positive_functional C hgeo longest J hJ rho
  obtain hp | hn := CarterGammaPositivePartitionR16.positive_or_negative
    C hBN hroot hgeo longest J hJ rho r hr
  · exact positive_mem C hBN hroot hgeo longest J hJ rho T hT hext hgen f hf r hp hr
  · have hnall := CarterGammaReflectionClosureR16.neg_mem C hBN hroot hgeo longest J rho r hr
    have he := chosenWeyl_eq_of_span_eq C hBN hroot hgeo longest J hJ rho r (-r) hr hnall
      (by rw [show -r = (-1 : ℚ) • r by simp,
        Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℚ) ≠ 0))])
    rw [he]
    exact positive_mem C hBN hroot hgeo longest J hJ rho T hT hext hgen f hf (-r) hn hnall

end Feit.CarterGammaReflectionGenerationR17
