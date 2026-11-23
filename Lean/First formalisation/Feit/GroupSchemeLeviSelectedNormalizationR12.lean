import Feit.GroupSchemeLeviFixedNormalizationR12
import Feit.FiniteModelFixedPowerR12
import Feit.FiniteModelCyclicSubgroupR12

/-! Choose the original subgroup correction and rational ambient conjugator
once, before selecting any subgroup of the cyclic image. Canonical positive
powers then give actual compatible fixed-group actions with the same witnesses.
Character-series covariance and identification of the cyclic image are separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLeviSelectedNormalizationR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open GroupSchemeNormTransportR12 FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open FiniteModelFixedPowerR12 LangNormCarrier

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))
variable {Q : Type*} [CommGroup Q] [Finite Q]

theorem exists_selected_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (i : H ⟶ G) [Mono i.hom.hom]
    (tauH FH : End H) (sigma F : End G)
    (hDomainH : FiniteModelSteinbergR11.Domain K k H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (y : base k ⟶ H.X) (y0 : base k ⟶ G.X) (phi : Q)
    (hroot : sigma ^ orderOf phi = F)
    (hreturnH : tauH ^ orderOf phi = innerEnd k H y * FH)
    (hreturnG : (innerEnd k G y0 * sigma) ^ orderOf phi =
      innerEnd k G (pointMap k i y) * F)
    (htau : tauH ≫ i = i ≫ (innerEnd k G y0 * sigma))
    (hF : FH ≫ i = i ≫ F)
    (hy0 : pointEnd k F y0 = y0)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥) :
    ∃ (b : base k ⟶ H.X) (h : base k ⟶ G.X)
      (hb : pointEnd k FH b = b)
      (hpH : (innerEnd k H b * tauH) ^ orderOf phi = FH)
      (hpG : (innerEnd k G (pointMap k i b * y0) * sigma) ^ orderOf phi = F)
      (hh : h⁻¹ * pointEnd k sigma h = pointMap k i b * y0)
      (hf : pointEnd k F h = h),
      twistedProduct (pointEnd k tauH) b (orderOf phi) = y⁻¹ ∧
      let tH := innerEnd k H b * tauH
      let tG := innerEnd k G (pointMap k i b * y0) * sigma
      let dH := FiniteModelSteinbergRootR12.domain_root K k H tH FH
        (orderOf phi) (orderOf_pos phi) hpH hDomainH
      let dG := corrected_domain k G K sigma hDomainG (pointMap k i b * y0) h hh
      let aH := fixedAut k H K tH FH (commute_of_power k H tH FH _ hpH) dH
      let aG := fixedAut k G K tG F (commute_of_power k G tG F _ hpG) dG
      let a0 := fixedAut k G K sigma F (commute_of_power k G sigma F _ hroot) hDomainG
      ∀ (E : Subgroup Q), E ≤ Subgroup.zpowers phi →
        let d := orderOf phi / Nat.card E
        0 < d ∧ E = Subgroup.zpowers (phi ^ d) ∧ orderOf (phi ^ d) = Nat.card E ∧
        FiniteModelSteinbergR11.Domain K k H (tH ^ d) ∧
        FiniteModelSteinbergR11.Domain K k G (tG ^ d) ∧
        FiniteModelSteinbergR11.Domain K k G (sigma ^ d) ∧
        (tH ^ d) ^ Nat.card E = FH ∧ (tG ^ d) ^ Nat.card E = F ∧
        (sigma ^ d) ^ Nat.card E = F ∧
        (aH ^ d) ^ Nat.card E = 1 ∧ (aG ^ d) ^ Nat.card E = 1 ∧
        (a0 ^ d) ^ Nat.card E = 1 ∧
        (rationalInner k G F h hf)⁻¹ * a0 ^ d * rationalInner k G F h hf = aG ^ d ∧
        (∀ x : fixedPoints k FH, ((aH ^ d) x).val = pointEnd k (tH ^ d) x.val) ∧
        (∀ x : fixedPoints k F, ((aG ^ d) x).val = pointEnd k (tG ^ d) x.val) ∧
        (∀ x : fixedPoints k F, ((a0 ^ d) x).val = pointEnd k (sigma ^ d) x.val) ∧
        ∀ x : fixedPoints k FH,
          fixedMap k i FH F hF ((aH ^ d) x) = (aG ^ d) (fixedMap k i FH F hF x) := by
  obtain ⟨b, h, hb, hpH, hpG, hh, hf, hn, hconj, _⟩ :=
    GroupSchemeLeviFixedNormalizationR12.exists_fixed_normalization
      K k H G hLang i tauH FH sigma F hDomainH hDomainG y y0
      (orderOf phi) (orderOf_pos phi) hroot hreturnH hreturnG htau hF hy0 hcenter
  let tH := innerEnd k H b * tauH
  let tG := innerEnd k G (pointMap k i b * y0) * sigma
  let dH := FiniteModelSteinbergRootR12.domain_root K k H tH FH
    (orderOf phi) (orderOf_pos phi) hpH hDomainH
  let dG := corrected_domain k G K sigma hDomainG (pointMap k i b * y0) h hh
  let aH := fixedAut k H K tH FH (commute_of_power k H tH FH _ hpH) dH
  let aG := fixedAut k G K tG F (commute_of_power k G tG F _ hpG) dG
  let a0 := fixedAut k G K sigma F (commute_of_power k G sigma F _ hroot) hDomainG
  refine ⟨b, h, hb, hpH, hpG, hh, hf, hn, ?_⟩
  dsimp only
  intro E hE
  let d := orderOf phi / Nat.card E
  obtain ⟨hd, hgen, horder, hDs, hps⟩ :=
    FiniteModelCyclicSubgroupR12.selected_power K k G sigma F hDomainG phi E hE hroot
  obtain ⟨_, _, _, hDH, hpHs⟩ :=
    FiniteModelCyclicSubgroupR12.selected_power K k H tH FH dH phi E hE hpH
  obtain ⟨_, _, _, hDG, hpGs⟩ :=
    FiniteModelCyclicSubgroupR12.selected_power K k G tG F dG phi E hE hpG
  have hmul : d * Nat.card E = orderOf phi :=
    (CyclicImageStepR8.subgroup_data phi E hE).2.2.1
  refine ⟨hd, hgen, horder, hDH, hDG, hDs, hpHs, hpGs, hps, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul, hmul]
    exact fixedAut_power k H K tH FH _ dH (orderOf phi) hpH
  · rw [← pow_mul, hmul]
    exact fixedAut_power k G K tG F _ dG (orderOf phi) hpG
  · rw [← pow_mul, hmul]
    exact fixedAut_power k G K sigma F _ hDomainG (orderOf phi) hroot
  · have hc : (rationalInner k G F h hf)⁻¹ * a0 * rationalInner k G F h hf = aG :=
      hconj
    have hp := map_pow (MulAut.conj ((rationalInner k G F h hf)⁻¹)) a0 d
    simpa only [MulAut.conj_apply, inv_inv, hc] using hp
  · exact fixedAut_pow_val K k H tH FH _ dH d
  · exact fixedAut_pow_val K k G tG F _ dG d
  · exact fixedAut_pow_val K k G sigma F _ hDomainG d
  · have hi : tH ≫ i = i ≫ tG := by
      simpa only [tH, tG, map_mul, mul_assoc] using
        corrected_intertwines k i tauH (innerEnd k G y0 * sigma) htau b
    exact fixedMap_pow_equivariant K k G H i FH F hF tH tG hi _ _ dH dG d

end Feit.GroupSchemeLeviSelectedNormalizationR12
