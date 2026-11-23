import Feit.FiniteModelFixedInclusionR12
import Feit.FiniteModelSteinbergRootR12
import Feit.GroupSchemeLeviRationalCorrectionR12

/-! One correction in the ORIGINAL subgroup and one rational ambient Lang
conjugator give actual compatible fixed-group automorphisms. Both actions
and their inclusion square are derived, with the SAME b and h throughout. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLeviFixedNormalizationR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open GroupSchemeNormTransportR12 FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open LangNormCarrier

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))

theorem exists_fixed_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (i : H ⟶ G) [Mono i.hom.hom]
    (tauH FH : End H) (sigma F : End G)
    (hDomainH : FiniteModelSteinbergR11.Domain K k H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (y : base k ⟶ H.X) (y0 : base k ⟶ G.X) (m : ℕ) (hm : 0 < m)
    (hroot : sigma ^ m = F)
    (hreturnH : tauH ^ m = innerEnd k H y * FH)
    (hreturnG : (innerEnd k G y0 * sigma) ^ m =
      innerEnd k G (pointMap k i y) * F)
    (htau : tauH ≫ i = i ≫ (innerEnd k G y0 * sigma))
    (hF : FH ≫ i = i ≫ F)
    (hy0 : pointEnd k F y0 = y0)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥) :
    ∃ (b : base k ⟶ H.X) (h : base k ⟶ G.X)
      (hb : pointEnd k FH b = b)
      (hpH : (innerEnd k H b * tauH) ^ m = FH)
      (hpG : (innerEnd k G (pointMap k i b * y0) * sigma) ^ m = F)
      (hh : h⁻¹ * pointEnd k sigma h = pointMap k i b * y0)
      (hf : pointEnd k F h = h),
      twistedProduct (pointEnd k tauH) b m = y⁻¹ ∧
      (rationalInner k G F h hf)⁻¹ *
          fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG *
          rationalInner k G F h hf =
        fixedAut k G K (innerEnd k G (pointMap k i b * y0) * sigma) F
          (commute_of_power k G (innerEnd k G (pointMap k i b * y0) * sigma) F m hpG)
          (corrected_domain k G K sigma hDomainG (pointMap k i b * y0) h hh) ∧
      ∀ x : fixedPoints k FH,
        fixedMap k i FH F hF
            (fixedAut k H K (innerEnd k H b * tauH) FH
              (commute_of_power k H (innerEnd k H b * tauH) FH m hpH)
              (FiniteModelSteinbergRootR12.domain_root K k H
                (innerEnd k H b * tauH) FH m hm hpH hDomainH) x) =
          fixedAut k G K (innerEnd k G (pointMap k i b * y0) * sigma) F
            (commute_of_power k G (innerEnd k G (pointMap k i b * y0) * sigma) F m hpG)
            (corrected_domain k G K sigma hDomainG (pointMap k i b * y0) h hh)
            (fixedMap k i FH F hF x) := by
  obtain ⟨b, h, hn, hb, hpH, hpG, hh, hf, _⟩ :=
    GroupSchemeLeviRationalCorrectionR12.exists_same_levi_correction
      K k H G hLang i tauH FH sigma F hDomainH hDomainG y y0 m hroot
      hreturnH hreturnG htau hF hy0 hcenter
  have hpG' : (innerEnd k G (pointMap k i b * y0) * sigma) ^ m = F := by
    simpa only [map_mul, mul_assoc] using hpG
  refine ⟨b, h, hb, hpH, hpG', hh, hf, hn, ?_, ?_⟩
  · exact lang_fixed_conjugate k G K sigma F hDomainG
      (pointMap k i b * y0) h hh hf m hroot hpG'
  · intro x
    have hi : (innerEnd k H b * tauH) ≫ i =
        i ≫ (innerEnd k G (pointMap k i b * y0) * sigma) := by
      simpa only [map_mul, mul_assoc] using
        corrected_intertwines k i tauH (innerEnd k G y0 * sigma) htau b
    exact fixedMap_equivariant k K i FH F hF
      (innerEnd k H b * tauH) (innerEnd k G (pointMap k i b * y0) * sigma) hi
      (commute_of_power k H (innerEnd k H b * tauH) FH m hpH)
      (commute_of_power k G (innerEnd k G (pointMap k i b * y0) * sigma) F m hpG')
      (FiniteModelSteinbergRootR12.domain_root K k H
        (innerEnd k H b * tauH) FH m hm hpH hDomainH)
      (corrected_domain k G K sigma hDomainG (pointMap k i b * y0) h hh) x

end Feit.GroupSchemeLeviFixedNormalizationR12
