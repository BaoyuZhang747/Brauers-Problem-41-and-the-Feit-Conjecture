import Feit.GroupSchemeLeviFixedNormalizationR12
import Feit.GroupSchemeConjugatedFixedInclusionR12

/-! The original correction construction yields one rational conjugator
before every power. Its conjugated original fixed inclusion is injective,
has the literal S-conjugation value, and has standard-action stable image. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLeviConjugatedInclusionR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open GroupSchemeNormTransportR12 FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12 LangNormCarrier

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))

theorem exists_conjugated_fixed_inclusion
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
    (hF : FH ≫ i = i ≫ F) (hy0 : pointEnd k F y0 = y0)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥) :
    ∃ (b : base k ⟶ H.X) (h : base k ⟶ G.X)
      (hb : pointEnd k FH b = b)
      (hpH : (innerEnd k H b * tauH) ^ m = FH)
      (hpG : (innerEnd k G (pointMap k i b * y0) * sigma) ^ m = F)
      (hh : h⁻¹ * pointEnd k sigma h = pointMap k i b * y0)
      (hf : pointEnd k F h = h),
      twistedProduct (pointEnd k tauH) b m = y⁻¹ ∧
      let tH := innerEnd k H b * tauH
      let dH := FiniteModelSteinbergRootR12.domain_root K k H tH FH m hm hpH hDomainH
      let aH := fixedAut k H K tH FH (commute_of_power k H tH FH m hpH) dH
      let a0 := fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
      let j := conjugatedFixedMap k i FH F hF h hf
      Function.Injective j ∧
      (∀ x : fixedPoints k FH, (j x).val = h * pointMap k i x.val * h⁻¹) ∧
      ∀ d : ℕ, (∀ x : fixedPoints k FH, j ((aH ^ d) x) = (a0 ^ d) (j x)) ∧
        j.range.map (a0 ^ d).toMonoidHom = j.range := by
  obtain ⟨b, h, hb, hpH, hpG, hh, hf, hn, _, _⟩ :=
    GroupSchemeLeviFixedNormalizationR12.exists_fixed_normalization
      K k H G hLang i tauH FH sigma F hDomainH hDomainG y y0 m hm
      hroot hreturnH hreturnG htau hF hy0 hcenter
  let tH := innerEnd k H b * tauH
  let dH := FiniteModelSteinbergRootR12.domain_root K k H tH FH m hm hpH hDomainH
  have hi : tH ≫ i = i ≫ (innerEnd k G (pointMap k i b * y0) * sigma) := by
    simpa only [tH, map_mul, mul_assoc] using
      corrected_intertwines k i tauH (innerEnd k G y0 * sigma) htau b
  refine ⟨b, h, hb, hpH, hpG, hh, hf, hn, ?_⟩
  dsimp only
  refine ⟨conjugatedFixedMap_injective k i FH F hF h hf,
    conjugatedFixedMap_val k i FH F hF h hf, ?_⟩
  intro d
  constructor
  · exact conjugatedFixedMap_pow_equivariant k K i FH F hF tH sigma
      (pointMap k i b * y0) h hh hf hi (commute_of_power k H tH FH m hpH)
      (commute_of_power k G sigma F m hroot) dH hDomainG d
  · exact conjugatedFixedMap_range_stable k K i FH F hF tH sigma
      (pointMap k i b * y0) h hh hf hi (commute_of_power k H tH FH m hpH)
      (commute_of_power k G sigma F m hroot) dH hDomainG d

end Feit.GroupSchemeLeviConjugatedInclusionR12
