import Feit.CentralDefectCentralizerGeometryR2
import Feit.CoprimeMultiplicitySourceGeometryR2

/-! The actual normalizer geometry in central_defect.tex87–98.

The hypotheses `E=TD`, central intersection, and `C_E(T)≤D` are explicit
general subgroup hypotheses here. This module neither declares D a defect
group nor assumes a source-specific block theorem. The normalizer, source
intersection, quotient map, properness and matched-pair group geometry are
derived from these hypotheses and the nontrivial actual outer action.
-/

noncomputable section
namespace Feit.CentralDefectNormalizerGeometryR2

variable {E : Type*} [Group E]

def lower (D : Subgroup E) : Subgroup E := Subgroup.normalizer D
def intersection (T D : Subgroup E) : Subgroup E := T ⊓ lower D

theorem defect_le_lower (D : Subgroup E) : D ≤ lower D := Subgroup.le_normalizer

theorem supplement (T D : Subgroup E) (hfactor : T ⊔ D = ⊤) : T ⊔ lower D = ⊤ := by
  apply top_unique
  rw [← hfactor]
  exact sup_le_sup_left (defect_le_lower D) T

theorem centralizer_le_lower (T D : Subgroup E)
    (hcentralizer : Subgroup.centralizer T ≤ D) : Subgroup.centralizer T ≤ lower D :=
  hcentralizer.trans (defect_le_lower D)

theorem intersection_subgroupOf (T D : Subgroup E) :
    (intersection T D).subgroupOf (lower D) = T.subgroupOf (lower D) :=
  Subgroup.inf_subgroupOf_right T (lower D)

instance intersection_normal_in_lower (T D : Subgroup E) [T.Normal] :
    ((intersection T D).subgroupOf (lower D)).Normal := by
  rw [intersection_subgroupOf]
  infer_instance

/-- The literal quotient H/M, with M the original ambient intersection,
is isomorphic to E/T by the original ambient quotient map. -/
def quotientEquiv (T D : Subgroup E) [T.Normal] (hfactor : T ⊔ D = ⊤) :
    (lower D) ⧸ (intersection T D).subgroupOf (lower D) ≃* E ⧸ T :=
  (QuotientGroup.quotientMulEquivOfEq (intersection_subgroupOf T D)).trans
    (CoprimeMultiplicitySourceGeometryR2.quotientEquiv T (lower D) (supplement T D hfactor))

@[simp] theorem quotientEquiv_mk (T D : Subgroup E) [T.Normal]
    (hfactor : T ⊔ D = ⊤) (h : lower D) :
    quotientEquiv T D hfactor
      (QuotientGroup.mk' ((intersection T D).subgroupOf (lower D)) h) =
        QuotientGroup.mk' T (h : E) := rfl

theorem quotient_isPGroup (T D : Subgroup E) [T.Normal] (hfactor : T ⊔ D = ⊤)
    (p : ℕ) (hquotient : IsPGroup p (E ⧸ T)) :
    IsPGroup p ((lower D) ⧸ (intersection T D).subgroupOf (lower D)) :=
  hquotient.of_equiv (quotientEquiv T D hfactor).symm

theorem intersection_proper (T D : Subgroup E) [T.Normal] [Group.IsPerfect T]
    (hfactor : T ⊔ D = ⊤)
    (hintersection : T ⊓ D ≤ (Subgroup.center T).map T.subtype)
    [Nontrivial ((conjugationImage T) ⧸ innerActionSubgroup T)] : intersection T D < T :=
  CentralDefectCentralizerGeometryR2.normalizer_intersection_lt_of_nontrivial_outer
    T D hfactor hintersection

/-- All actual subgroup conditions for the normalizer branch, with the
group geometry constructed rather than provided as a premise. -/
theorem geometry (T D : Subgroup E) [T.Normal] [Group.IsPerfect T]
    (hfactor : T ⊔ D = ⊤)
    (hintersection : T ⊓ D ≤ (Subgroup.center T).map T.subtype)
    (hcentralizer : Subgroup.centralizer T ≤ D)
    [Nontrivial ((conjugationImage T) ⧸ innerActionSubgroup T)] : MatchedPairGeometry T (lower D) :=
  CoprimeMultiplicitySourceGeometryR2.geometry T (lower D)
    (supplement T D hfactor) (centralizer_le_lower T D hcentralizer)
    (intersection_proper T D hfactor hintersection)

end Feit.CentralDefectNormalizerGeometryR2
