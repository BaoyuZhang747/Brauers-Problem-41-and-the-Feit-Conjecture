import Feit.CarterLiftAveragesR15
import Feit.CarterPositiveLeviIntersectionR15
import Feit.CarterTorusPCoreR15
import Feit.CarterLocalRankOneRepresentationR16
import Feit.TorusGeneratedLineExtensionR19

/-! Extend the SAME torus line to the actual root-generated Levi, killing
its root-generated subgroup. The torus intersection kernel condition is an
explicit intermediate geometric obligation, not a new Carter source input.
The constructed line restricts to the literal existing local inflation. -/
noncomputable section
open scoped Classical Pointwise
namespace Feit.CarterPrincipalLeviLineR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem torus_normalizes_generated (K : Finset I) :
    D.T ≤ Subgroup.normalizer (C.generatedRoots (C.rootsIn K) : Set G) := by
  intro t ht
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  exact CarterLiftAveragesR15.torus_conjugate_generatedRoots C hBN ⟨t, ht⟩ _

include hBN in
theorem generated_normal (K : Finset I) :
    ((C.generatedRoots (C.rootsIn K)).subgroupOf (C.levi K)).Normal :=
  Subgroup.normal_subgroupOf_sup_of_le_normalizer (torus_normalizes_generated C hBN K)

include hBN in
theorem exists_levi_line (K : Finset I) (lam : C.levi ∅ →* ℂˣ)
    (hkill : ∀ t : C.levi ∅, (t : G) ∈ C.generatedRoots (C.rootsIn K) → lam t = 1) :
    ∃ ψ : C.levi K →* ℂˣ,
      (∀ x : C.levi K, (x : G) ∈ C.generatedRoots (C.rootsIn K) → ψ x = 1) ∧
      ∀ t : C.levi ∅, ψ ⟨t, by
        have ht : (t : G) ∈ D.T := by
          simpa only [CarterTorusPCoreR15.levi_empty C] using t.property
        exact (show D.T ≤ C.levi K from le_sup_left) ht⟩ = lam t := by
  let e : D.T ≃* C.levi ∅ :=
    MulEquiv.subgroupCongr (CarterTorusPCoreR15.levi_empty C).symm
  let lamT : D.T →* ℂˣ := lam.comp e.toMonoidHom
  have hk : ∀ t : D.T, (t : G) ∈ C.generatedRoots (C.rootsIn K) → lamT t = 1 := by
    intro t ht
    exact hkill (e t) ht
  obtain ⟨psi, hpsiN, hpsiT⟩ := TorusGeneratedLineExtensionR19.exists_line
    D.T (C.generatedRoots (C.rootsIn K)) (torus_normalizes_generated C hBN K)
    hBN.torus_abelian lamT hk
  refine ⟨psi, hpsiN, ?_⟩
  intro t
  calc
    psi ⟨t, _⟩ =
        psi ⟨e.symm t, (show D.T ≤ C.levi K from le_sup_left)
          (e.symm t).property⟩ := by
      apply congrArg psi
      apply Subtype.ext
      rfl
    _ = lam (e (e.symm t)) := hpsiT (e.symm t)
    _ = lam t := congrArg lam (e.apply_symm_apply t)

include hBN in
theorem local_radical_le_generated (hproduct : ReducedWordProduct C)
    (hgeo : LeviGeometry C) (K : Finset I) (hK : K ⊆ b.support) :
    localRadical C b ∅ K ≤ C.generatedRoots (C.rootsIn K) := by
  have hRU : C.radical b ∅ ≤ D.U := by
    rw [← positiveLeviU_sup_radical C hBN hproduct ∅]
    exact le_sup_right
  have hV : localRadical C b ∅ K ≤ positiveLeviU C K := by
    rw [CarterPositiveLeviIntersectionR15.positiveLeviU_eq_U_inf_levi
      C hBN hproduct (standardGeometry C hgeo) K hK]
    exact inf_le_inf_right _ hRU
  apply hV.trans
  refine iSup_le fun a => iSup_le fun ha => ?_
  exact le_iSup_of_le a (le_iSup_of_le ha.2 le_rfl)

include hBN in
theorem exists_local_line (hproduct : ReducedWordProduct C)
    (hgeo : LeviGeometry C) (K : Finset I) (hK : K ⊆ b.support)
    (lam : C.levi ∅ →* ℂˣ)
    (hkill : ∀ t : C.levi ∅, (t : G) ∈ C.generatedRoots (C.rootsIn K) → lam t = 1) :
    ∃ ψ : C.levi K →* ℂˣ,
      (∀ x : C.levi K, (x : G) ∈ C.generatedRoots (C.rootsIn K) → ψ x = 1) ∧
      ∀ x : (localParabolic C b ∅ K).subgroupOf (C.levi K),
        ψ x.val = lam ((hgeo.local_split b ∅ K (Finset.empty_subset K) hK).projection
          (localInclusion C b ∅ K x)) := by
  obtain ⟨ψ, hψN, hψT⟩ := exists_levi_line C hBN K lam hkill
  refine ⟨ψ, hψN, ?_⟩
  intro x
  let s := hgeo.local_split b ∅ K (Finset.empty_subset K) hK
  obtain ⟨t, u, htu⟩ := s.product (localInclusion C b ∅ K x)
  have hT : C.levi ∅ ≤ C.levi K := by
    rw [CarterTorusPCoreR15.levi_empty C]
    exact le_sup_left
  have hU : localRadical C b ∅ K ≤ C.levi K := inf_le_right
  let t' : C.levi K := ⟨t, hT t.property⟩
  let u' : C.levi K := ⟨u, hU u.property⟩
  have hx : x.val = t' * u' := Subtype.ext htu
  have hproj : s.projection (localInclusion C b ∅ K x) = t := by
    letI := s.normal
    exact ParabolicLeviProjectionR13.projection_of_factor _ _ _ _ _
      s.disjoint s.product _ t u htu
  change ψ x.val = lam (s.projection (localInclusion C b ∅ K x))
  rw [hproj, hx, map_mul, hψN u' (local_radical_le_generated C hBN hproduct hgeo K hK u.property),
    mul_one]
  exact hψT t

end Feit.CarterPrincipalLeviLineR19
