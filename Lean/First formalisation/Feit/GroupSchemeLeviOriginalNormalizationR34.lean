import Feit.GroupSchemeLeviReturnSeedR34
import Feit.GroupSchemeLeviConjugatedInclusionR12

/-! The original pair-preserving correction yields the rational normalized
Levi inclusion. The initial return is derived, and every positive-power
stability statement uses the SAME rational conjugator. The original pair
stabilizer and its descent to the finite ambient remain explicit inputs. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLeviOriginalNormalizationR34
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open GroupSchemeNormTransportR12 FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12 CyclicAutomorphismAmbient LangNormCarrier

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))

/-- Normalize the original Levi using its pair stabilizer, without assuming a return. -/
theorem exists_original_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (i : H ⟶ G) [Mono i.hom.hom]
    (tauH FH : End H) (sigma F : End G)
    (hDomainH : FiniteModelSteinbergR11.Domain K k H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (m : ℕ) (hm : 0 < m) (hroot : sigma ^ m = F) (y0 : fixedPoints k F)
    (htau : tauH ≫ i = i ≫ (innerEnd k G y0.val * sigma))
    (hF : FH ≫ i = i ≫ F)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥) :
    let a0 := fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
    ∀ (P : Subgroup (Ambient a0)),
      (⟨y0, generatorAut a0⟩ : Ambient a0) ∈ P →
      (∀ z : fixedPoints k F, (SemidirectProduct.inl z : Ambient a0) ∈ P →
        z ∈ (fixedMap k i FH F hF).range) →
      ∃ (y : fixedPoints k FH) (b : base k ⟶ H.X) (h : base k ⟶ G.X)
        (hb : pointEnd k FH b = b)
        (hpH : (innerEnd k H b * tauH) ^ m = FH)
        (hpG : (innerEnd k G (pointMap k i b * y0.val) * sigma) ^ m = F)
        (hh : h⁻¹ * pointEnd k sigma h = pointMap k i b * y0.val)
        (hf : pointEnd k F h = h),
        pointMap k i y.val = twistedProduct (pointEnd k sigma) y0.val m ∧
        twistedProduct (pointEnd k tauH) b m = y.val⁻¹ ∧
        let tH := innerEnd k H b * tauH
        let dH := FiniteModelSteinbergRootR12.domain_root K k H tH FH m hm hpH hDomainH
        let aH := fixedAut k H K tH FH (commute_of_power k H tH FH m hpH) dH
        let j := conjugatedFixedMap k i FH F hF h hf
        Function.Injective j ∧
        (∀ x : fixedPoints k FH, (j x).val = h * pointMap k i x.val * h⁻¹) ∧
        ∀ d : ℕ, (∀ x : fixedPoints k FH, j ((aH ^ d) x) = (a0 ^ d) (j x)) ∧
          j.range.map (a0 ^ d).toMonoidHom = j.range := by
  change ∀ P : Subgroup (Ambient (fixedAut k G K sigma F
    (commute_of_power k G sigma F m hroot) hDomainG)), _
  intro P hword hnormal
  obtain ⟨y, hnorm, hreturnG, hreturnH⟩ :=
    GroupSchemeLeviReturnSeedR34.exists_return_seed K k H G
      i tauH FH sigma F hDomainG m hroot y0 htau hF P hword hnormal
  obtain ⟨b, h, hb, hpH, hpG, hh, hf, hn, hj⟩ :=
    GroupSchemeLeviConjugatedInclusionR12.exists_conjugated_fixed_inclusion
      K k H G hLang i tauH FH sigma F hDomainH hDomainG y.val y0.val m hm
      hroot hreturnH hreturnG htau hF y0.property hcenter
  exact ⟨y, b, h, hb, hpH, hpG, hh, hf, hnorm, hn, hj⟩

end Feit.GroupSchemeLeviOriginalNormalizationR34
