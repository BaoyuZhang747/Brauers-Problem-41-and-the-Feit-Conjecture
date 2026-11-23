import Feit.CarterPositiveTransportFamilyR24
import Feit.CarterBaseTransportLawsR15
import Feit.CyclicLiftIdentityCorrectionR24

/-! At the identity relative Weyl element the retained original operator is
the literal field transport and centralizes the full original commutant.
The SAME family is retained throughout. Its original constructor still needs
hwhole and rational square normalization; neither is removed here. Canonical
corner correction B=1 may consequently be chosen before a component extension
is constructed. No prescribed arbitrary B is asserted equal to one. -/
noncomputable section
namespace Feit.CarterFixedTransportCentralizerR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterGammaCanonicalReflectionR17 CarterGammaCoxeterPresentationR17
open CarterPositiveTransportFamilyR24
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem representative_one : C.representative 1 = 1 :=
  congrArg (fun n : D.N => (n : G)) C.lift_one

theorem imageSimple_one (J : Finset I) : C.imageSimple 1 J = J := by
  have ha : (C.act 1).toEmbedding = Function.Embedding.refl I := by
    ext i
    change C.act 1 i = i
    simp [RootCoordinates.act]
  change J.map (C.act 1).toEmbedding = J
  rw [ha, Finset.map_refl]

theorem relativeEquiv_one (J : Finset I) (hu : C.imageSimple 1 J = J)
    (x : X ⧸ C.rootSpan J) : relativeEquiv C J 1 hu x = x := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  change (C.rootSpan J).mkQ ((C.rootWeyl 1) • y) = (C.rootSpan J).mkQ y
  rw [map_one, one_smul]

section Operator
variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative 1)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative 1) l) = rho l)

/-- The same source matrix gives the unaveraged field operator, without
any period or square-normalization premise. -/
theorem corrected_value_one (z : ℚ)
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho) :
    (CarterOriginalCorrectedPeriodR16.corrected C hBN hroot hgeo F J hJ
      1 (imageSimple_one C J) rho Xi hext z f).val =
      RadicalSemilinearReturnR13.transport F.phi
        (sourceUnit F.phi (C.levi J) (C.representative 1) Xi).val f.val := by
  let h := hgeo.full b J hJ
  let h' := hgeo.full (CarterTransportedBaseR15.movedBase C 1 b) J
    (CarterOriginalCorrectedPeriodR16.target_subset C J hJ 1 (imageSimple_one C J))
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (CarterTransportedBaseR15.movedBase C 1 b) J).subgroupOf
    (C.parabolic (CarterTransportedBaseR15.movedBase C 1 b) J)).Normal := h'.normal
  have hv := CyclicLiftIdentityCorrectionR24.corrected_value_of_identity
    (C.levi J) (C.parabolic b J) (C.radical b J)
    (C.parabolic (CarterTransportedBaseR15.movedBase C 1 b) J)
    (C.radical (CarterTransportedBaseR15.movedBase C 1 b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product rho F.phi (C.representative 1)
    (F.levi_map J)
    (CarterSourceFieldCharacterR15.representative_normalizes
      C hBN hroot J 1 (imageSimple_one C J)) Xi hext
    (CarterOriginalCorrectedPeriodR16.original_parabolic_map
      C hBN hroot F J 1 (imageSimple_one C J))
    (by
      intro x hx
      rw [← CarterOriginalCorrectedPeriodR16.original_radical_map
        C hBN hroot F J 1 (imageSimple_one C J)]
      exact ⟨x, hx, rfl⟩)
    (representative_one C)
    (congrArg (fun base : P.Base => C.radical base J)
      (CarterBaseTransportLawsR15.movedBase_one C b)) f
  change (CyclicLiftCorrectedCarrierR14.corrected
    (C.levi J) (C.parabolic b J) (C.radical b J)
    (C.parabolic (CarterTransportedBaseR15.movedBase C 1 b) J)
    (C.radical (CarterTransportedBaseR15.movedBase C 1 b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product rho F.phi (C.representative 1)
    (F.levi_map J)
    (CarterSourceFieldCharacterR15.representative_normalizes
      C hBN hroot J 1 (imageSimple_one C J)) Xi hext
    (CarterOriginalCorrectedPeriodR16.original_parabolic_map
      C hBN hroot F J 1 (imageSimple_one C J))
    (by
      intro x hx
      rw [← CarterOriginalCorrectedPeriodR16.original_radical_map
        C hBN hroot F J 1 (imageSimple_one C J)]
      exact ⟨x, hx, rfl⟩)
    (z ^ C.coxeter.length (1 : D.W)) f).val = _
  rw [CoxeterSystem.length_one, pow_zero]
  exact hv
end Operator

section Family
variable {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative 1)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative 1) l) = rho l)
  (z : ℚ) (r : ℕ)
  (W : TransportFamily C hstruct hroot hlevi F J hJ 1 (imageSimple_one C J)
    rho Xi hext z r)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "R" => CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho

theorem tau_apply (i : W.T) : W.tau i = i := by
  obtain ⟨c, hc, ha⟩ := W.root_action i
  have hi : i = W.tau i := W.hlin.eq_of_smul_apply_eq_smul_apply
    1 c i (W.tau i) one_ne_zero
    (by simpa only [one_smul, relativeEquiv_one] using ha)
  exact hi.symm

theorem Q_field_value (f : CP) (g : G) :
    (W.Q.val f).val g =
      (sourceUnit F.phi (C.levi J) (C.representative 1) Xi).val (f.val (F.phi.symm g)) := by
  rw [W.Q_value]
  exact congrFun (corrected_value_one C hstruct.2.2.2.2.1 (hroot hstruct)
    (hg) F J hJ rho Xi hext z f) g

/-- Full commutant centrality is derived from the retained original realization,
not assumed for its generators or for a selected component. -/
theorem Q_commutes (a : Representation.IntertwiningMap (R) (R)) :
    Commute W.Q.val a.toLinearMap := by
  let M := matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho W.T W.hTall W.hlin
  let q : W.T → ℂ := fun i => (W.parameter i : ℂ)
  let delta := HeckeDiagramAutomorphismR18.automorphism ℂ M q W.tau
    W.matrix_preserved (fun i => congrArg (fun c : ℚ => (c : ℂ)) (W.parameter_preserved i))
  have hd : delta.toAlgHom = AlgHom.id ℂ (CoxeterHeckePresentationR2.Algebra ℂ M q) := by
    apply CoxeterHeckePresentationR2.hom_ext ℂ M q
    intro i
    change delta (CoxeterHeckePresentationR2.generator ℂ M q i) =
      CoxeterHeckePresentationR2.generator ℂ M q i
    exact (HeckeDiagramAutomorphismR18.automorphism_generator ℂ M q W.tau
      W.matrix_preserved
      (fun i => congrArg (fun c : ℚ => (c : ℂ)) (W.parameter_preserved i)) i).trans
      (congrArg (CoxeterHeckePresentationR2.generator ℂ M q)
        (tau_apply C hstruct hroot hlevi F J hJ rho Xi hext z r W i))
  have hid (x : CoxeterHeckePresentationR2.Algebra ℂ M q) : delta x = x :=
    DFunLike.congr_fun hd x
  have h := W.Phi_action (W.Phi.symm a)
  change W.Q.val.comp ((W.Phi (W.Phi.symm a)).toLinearMap.comp W.Q.inv) =
    (W.Phi (delta (W.Phi.symm a))).toLinearMap at h
  rw [hid, W.Phi.apply_symm_apply] at h
  change W.Q.val * a.toLinearMap * W.Q.inv = a.toLinearMap at h
  have ht := congrArg (fun f : Module.End ℂ CP => f * W.Q.val) h
  change W.Q.val * a.toLinearMap = a.toLinearMap * W.Q.val
  simpa only [mul_assoc, W.Q.inv_val, mul_one] using ht
end Family

end Feit.CarterFixedTransportCentralizerR24
