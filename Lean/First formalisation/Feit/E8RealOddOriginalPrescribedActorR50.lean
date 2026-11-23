import Feit.NormalizerCyclicQuotientR14
import Feit.CharacterExtensionPreimage
import Feit.MatchedRestriction

/-! Original real-odd nonsplit actor and the GIVEN outer subgroup. The
period is the quotient order, not the order of the field automorphism.
The actual relation phi^f=n with n in M derives the literal intersection.
The inverse image of E0 and its intersection with the same H retain the
exact quotient E0; no split complement or replacement odd subgroup is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalPrescribedActorR50
open NormalizerCyclicQuotientR14 (carrier)
open CharacterExtensions (quotientPreimage le_quotientPreimage preimageQuotientEquiv)

variable {A : Type*} [Group A] [Finite A]
  (N M : Subgroup A) [N.Normal] (phi : A)

theorem original_intersection
    (hMN : M ≤ N) (hnorm : phi ∈ Subgroup.normalizer (M : Set A))
    (f : ℕ) (horder : orderOf (QuotientGroup.mk' N phi) = f)
    (n : A) (hn : n ∈ M) (hpower : phi ^ f = n) :
    N ⊓ carrier M phi = M := by
  rw [inf_comm]
  apply NormalizerCyclicQuotientR14.intersection N M phi hMN hnorm
  simpa only [horder, hpower] using hn

theorem original_geometry
    (hnorm : phi ∈ Subgroup.normalizer (M : Set A))
    (f : ℕ) (horder : orderOf (QuotientGroup.mk' N phi) = f)
    (n : A) (hn : n ∈ M) (hpower : phi ^ f = n)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N phi) = ⊤)
    (hproper : M < N) (hcentralizer : Subgroup.centralizer (N : Set A) = ⊥) :
    MatchedPairGeometry N (carrier M phi) := by
  apply CoprimeMultiplicitySourceGeometryR2.geometry N (carrier M phi)
    (NormalizerCyclicQuotientR14.ambient_cover N M phi hgen)
  · rw [hcentralizer]
    exact bot_le
  · rw [original_intersection N M phi hproper.le hnorm f horder n hn hpower]
    exact hproper

variable (E0 : Subgroup (A ⧸ N))

theorem original_prescribed_cover
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N phi) = ⊤) :
    N.subgroupOf (quotientPreimage N E0) ⊔
      (carrier M phi).subgroupOf (quotientPreimage N E0) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨n, h, he⟩ := CoprimeMultiplicitySourceGeometryR2.factor N (carrier M phi)
    (NormalizerCyclicQuotientR14.ambient_cover N M phi hgen) (x : A)
  have hnA := le_quotientPreimage N E0 n.property
  have hhA : (h : A) ∈ quotientPreimage N E0 := by
    have hx := (quotientPreimage N E0).mul_mem
      ((quotientPreimage N E0).inv_mem hnA) x.property
    rw [he] at hx
    simpa only [inv_mul_cancel_left] using hx
  have hx : (⟨(n : A), hnA⟩ : quotientPreimage N E0) *
      (⟨(h : A), hhA⟩ : quotientPreimage N E0) = x := Subtype.ext he.symm
  rw [← hx]
  exact Subgroup.mul_mem_sup n.property h.property

def original_prescribed_lower_quotient
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N phi) = ⊤) :
    ((carrier M phi).subgroupOf (quotientPreimage N E0) ⧸
      (N.subgroupOf (quotientPreimage N E0)).subgroupOf
        ((carrier M phi).subgroupOf (quotientPreimage N E0))) ≃* E0 :=
  (CoprimeMultiplicitySourceGeometryR2.quotientEquiv
    (N.subgroupOf (quotientPreimage N E0))
    ((carrier M phi).subgroupOf (quotientPreimage N E0))
    (original_prescribed_cover N M phi E0 hgen)).trans
      (preimageQuotientEquiv N E0)

theorem original_prescribed_intersection
    (hMN : M ≤ N) (hnorm : phi ∈ Subgroup.normalizer (M : Set A))
    (f : ℕ) (horder : orderOf (QuotientGroup.mk' N phi) = f)
    (n : A) (hn : n ∈ M) (hpower : phi ^ f = n) :
    N.subgroupOf (quotientPreimage N E0) ⊓
      (carrier M phi).subgroupOf (quotientPreimage N E0) =
        M.subgroupOf (quotientPreimage N E0) := by
  ext x
  change ((x : A) ∈ N ∧ (x : A) ∈ carrier M phi) ↔ (x : A) ∈ M
  change (x : A) ∈ (N ⊓ carrier M phi : Subgroup A) ↔ (x : A) ∈ M
  rw [original_intersection N M phi hMN hnorm f horder n hn hpower]

theorem original_prescribed_geometry
    (hnorm : phi ∈ Subgroup.normalizer (M : Set A))
    (f : ℕ) (horder : orderOf (QuotientGroup.mk' N phi) = f)
    (n : A) (hn : n ∈ M) (hpower : phi ^ f = n)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N phi) = ⊤)
    (hproper : M < N) (hcentralizer : Subgroup.centralizer (N : Set A) = ⊥) :
    MatchedPairGeometry (N.subgroupOf (quotientPreimage N E0))
      ((carrier M phi).subgroupOf (quotientPreimage N E0)) :=
  (original_geometry N M phi hnorm f horder n hn hpower hgen hproper hcentralizer).restrict
    (quotientPreimage N E0) (le_quotientPreimage N E0)

set_option pp.maxSteps 20000 in
#check original_intersection
set_option pp.maxSteps 20000 in
#check original_geometry
set_option pp.maxSteps 20000 in
#check original_prescribed_cover
set_option pp.maxSteps 20000 in
#check original_prescribed_lower_quotient
set_option pp.maxSteps 20000 in
#check original_prescribed_intersection
set_option pp.maxSteps 20000 in
#check original_prescribed_geometry
end Feit.E8RealOddOriginalPrescribedActorR50
