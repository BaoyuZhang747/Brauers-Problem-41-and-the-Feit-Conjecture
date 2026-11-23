import Feit.CarterPrincipalTransferKernelR20
import Feit.CarterPrincipalLeviLineR19
import Feit.TypeA4PairPointRationalityR21

/-! In the printed split branch, transfer and the order-five source line
force the actual rank-one torus intersection into the kernel. The SAME line
then extends to the actual local Levi and restricts to its local inflation.
The equality |k| = p^f is an explicit, still unproved original-field
attachment; it is not a new registered Carter input or a supplied kernel. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalSplitTransferKernelR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hG1 : FullToReducedGeometry C)

include hBN hproduct hroot hgeo pin hG1 in
theorem kernel_of_field_card (f : ℕ) (hcard : Fintype.card k = p ^ f)
    (hp : orderOf (p : ZMod 5) = 4) (hf : 4 ∣ f)
    (i : b.support) (lam : C.levi ∅ →* ℂˣ)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (C.coxeter.simple i)) (hlam : orderOf lam = 5) :
    ∀ t : C.levi ∅,
      (t : G) ∈ C.generatedRoots (C.rootsIn {i.val}) → lam t = 1 := by
  have hq := TypeA4PairPointRationalityR21.power_mod_five p f hp hf
  have hmod : (Fintype.card k + 1) ≡ 2 [MOD 5] := by
    change (Fintype.card k + 1) % 5 = 2 % 5
    rw [hcard, Nat.add_mod, hq]
  intro t ht
  have h5 : lam ^ 5 = 1 := by
    simpa only [hlam] using pow_orderOf_eq_one lam
  have ht5 : lam t ^ 5 = 1 := by
    simpa using DFunLike.congr_fun h5 t
  have htransfer := CarterPrincipalTransferKernelR20.torus_intersection_power
    C hBN hproduct hroot (standardGeometry C hgeo) pin hG1 i lam hpair t ht
  have hsquare : lam t ^ 2 = 1 :=
    (pow_eq_pow_of_modEq hmod ht5).symm.trans htransfer
  have hsq : lam t * lam t = 1 := by
    simpa only [pow_two] using hsquare
  have hr : lam t ^ 5 = lam t := by
    calc
      lam t ^ 5 = ((lam t * lam t) * (lam t * lam t)) * lam t := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = lam t := by simp only [hsq, one_mul]
  exact hr.symm.trans ht5

include hBN hproduct hroot hgeo pin hG1 in
theorem exists_local_line (f : ℕ) (hcard : Fintype.card k = p ^ f)
    (hp : orderOf (p : ZMod 5) = 4) (hf : 4 ∣ f)
    (i : b.support) (lam : C.levi ∅ →* ℂˣ)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (C.coxeter.simple i)) (hlam : orderOf lam = 5) :
    ∃ ψ : C.levi {i.val} →* ℂˣ,
      (∀ x : C.levi {i.val},
        (x : G) ∈ C.generatedRoots (C.rootsIn {i.val}) → ψ x = 1) ∧
      ∀ x : (localParabolic C b ∅ {i.val}).subgroupOf (C.levi {i.val}),
        ψ x.val = lam ((hgeo.local_split b ∅ {i.val}
          (Finset.empty_subset {i.val})
          (Finset.singleton_subset_iff.mpr i.property)).projection
            (localInclusion C b ∅ {i.val} x)) := by
  exact CarterPrincipalLeviLineR19.exists_local_line C hBN hproduct hgeo
    {i.val} (Finset.singleton_subset_iff.mpr i.property) lam
    (kernel_of_field_card C hBN hproduct hroot hgeo pin hG1
      f hcard hp hf i lam hpair hlam)

end Feit.CarterPrincipalSplitTransferKernelR21
