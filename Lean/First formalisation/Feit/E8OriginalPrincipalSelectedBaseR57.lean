import Feit.E8OriginalPrincipalRootDictionaryR57
import Feit.E8SelectedPositiveFamilyR57
import Feit.RootBaseSpanSignsR15
import Feit.CarterGammaExtremeRayR17

/-! The SAME selected principal family equals the original restricted base.

Q is the root pairing of the SAME dual centralizer, indexed by the natural
characters annihilating the GIVEN point. Its root restriction and inherited
positive system are explicit original model dictionaries. They contain no
selected T, labeling or Hecke outcome. The empty-Levi quotient is retained;
its projection is injective because its defining root span is bottom.

This caller combines the native order-five Gamma criterion with the existing
root-base expansion and finite extreme-ray comparison. It selects no W/Xi/T
and performs no root-system classification. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators
namespace Feit.E8OriginalPrincipalSelectedBaseR57
open AlgebraicSchemeActionR8 E8A4PairCentralIsogenyStatementR57
open TypeA4PairGlueLatticeR20 CarterSplitRootCarrierR14
open CarterOriginalBaseFactProposalsR14 E8OriginalPrincipalRootDictionaryR57
open PositiveExtremeRayR17 FinitePositiveConeGeneratorsR17

private theorem positive_base_combination
    {A V Z Z' : Type*} [Fintype A]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup Z] [Module ℚ Z]
    [AddCommGroup Z'] [Module ℚ Z']
    {Q : RootPairing A ℚ Z Z'} (beta : Q.Base)
    (m : Z →ₗ[ℚ] V) (hm : Function.Injective m)
    (a : A) (ha : beta.IsPos a) :
    NonnegativeCombination (beta.support.image (m ∘ Q.root)) (m (Q.root a)) := by
  obtain ⟨c, hc, hpos, _⟩ := RootBaseSpanSignsR15.exists_signed_expansion beta a
  let r : A → V := m ∘ Q.root
  have hr : Function.Injective r := hm.comp Q.root.injective
  let d : V → ℚ := Function.extend r c (fun _ => 0)
  have hd (i : A) : d (r i) = c i := hr.extend_apply c (fun _ => 0) i
  refine ⟨d, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [hd]
    exact hpos ha i
  · change (∑ x ∈ beta.support.image r, d x • x) = m (Q.root a)
    rw [Finset.sum_image (fun i _ j _ he => hr he)]
    simp_rw [hd]
    change (∑ i ∈ beta.support, c i • m (Q.root i)) = m (Q.root a)
    rw [hc, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (map_smul m (c i) (Q.root i)).symm)

variable (K : Type) [Field K]
  (Dstar : Grp (Over (Spec (CommRingCat.of K))))
  (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L Dstar)
  {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (lam : C.levi ∅ →* ℂˣ) (sD : base K ⟶ Dstar.X)
  (rootStar : I → L) (rootCoroot : I → L → ℤ)
  (dualAction : D.W →* MulAut (base K ⟶ Dstar.X))

/-- The original restricted positive base identifies the GIVEN complete
selected T. Actual Q/root and positive-Borel interpretation remain explicit. -/
theorem selected_eq_original_base
    (hinput : OriginalPrincipalRootInput K Dstar L coordinates C hgeo longest
      lam sD rootStar rootCoroot dualAction)
    (horder : orderOf sD = 5)
    (Q : RootPairing {a : I // rootValue K Dstar L coordinates (rootStar a) sD = 1}
      ℚ X Y)
    (beta : Q.Base)
    (hQroot : ∀ a, Q.root a = P.root a.val)
    (hpositive : ∀ a, beta.IsPos a ↔ b.IsPos a.val)
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hext : ∀ t ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam)) t)
    (hgen : ∀ x ∈ positiveRelativeGamma C hgeo longest ∅
      (linearCharacterRepresentation lam), NonnegativeCombination T x) :
    T = beta.support.image ((C.rootSpan ∅).mkQ ∘ Q.root) := by
  let m := (C.rootSpan ∅).mkQ
  have hbot : C.rootSpan ∅ = ⊥ := by
    simp only [RootCoordinates.rootSpan, Finset.coe_empty, Set.image_empty,
      Submodule.span_empty]
  have hm : Function.Injective m := by
    apply LinearMap.ker_eq_bot.mp
    change LinearMap.ker (C.rootSpan ∅).mkQ = ⊥
    rw [Submodule.ker_mkQ, hbot]
  have hGamma (a : I) := gamma_iff_root_value_eq_one
    K Dstar L coordinates C hgeo longest lam sD rootStar rootCoroot
      dualAction hinput horder a
  obtain ⟨f, hf⟩ := CarterGammaExtremeRayR17.exists_positive_functional
    C hgeo longest ∅ (Finset.empty_subset _) (linearCharacterRepresentation lam)
  refine E8SelectedPositiveFamilyR57.selected_eq_canonical
    (positiveRelativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam))
    T (beta.support.image (m ∘ Q.root)) ?_ ?_ hext hgen ?_ f hf ?_
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨a.val, ⟨(hGamma a.val).mpr a.property,
      (hpositive a).mp (beta.isPos_of_mem_support ha)⟩, ?_⟩
    change m (P.root a.val) = m (Q.root a)
    rw [hQroot]
  · have hlin := beta.linearIndepOn_root.map_injOn m hm.injOn
    rw [Finset.coe_image]
    convert hlin.id_image using 1 <;> rfl
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := hx
    let a' : {a : I // rootValue K Dstar L coordinates (rootStar a) sD = 1} :=
      ⟨a, (hGamma a).mp ha.1⟩
    have h := positive_base_combination beta m hm a' ((hpositive a').mpr ha.2)
    simpa only [hQroot, relativeRoot] using h
  · intro x hx y hy c hc hxy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨a', ha', rfl⟩ := hy
    have hr : P.root a = c • P.root a' := by
      apply hm
      change m (P.root a) = m (c • P.root a')
      rw [map_smul]
      exact hxy
    have hdep : ¬ LinearIndependent ℚ ![P.root a, P.root a'] := by
      intro h
      have hz := h.eq_zero_of_pair' (show (1 : ℚ) • P.root a = c • P.root a' by
        simpa only [one_smul] using hr)
      exact one_ne_zero hz.1
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) a a' hdep with he | he
    · exact congrArg m he
    · have hneg : relativeRoot C ∅ a = -relativeRoot C ∅ a' := by
        change m (P.root a) = -m (P.root a')
        rw [he, map_neg]
      have hxpos := hf _ ⟨a, ha, rfl⟩
      have hypos := hf _ ⟨a', ha', rfl⟩
      rw [hneg, map_neg] at hxpos
      linarith

end Feit.E8OriginalPrincipalSelectedBaseR57
