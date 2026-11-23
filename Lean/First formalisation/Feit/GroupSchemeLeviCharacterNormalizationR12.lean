import Feit.GroupSchemeLeviFixedNormalizationR12
import Feit.CyclicCharacterStabilizerR12

/-! The original normalization chooses one b and one rational h before
every character. The actual cyclic stabilizer on the F-fixed group then
selects powers fixing that SAME character for both standard and corrected
actions. The finite-group action order only divides the scheme return m;
no equality between these two orders is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLeviCharacterNormalizationR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open GroupSchemeNormTransportR12 FiniteModelFixedActionR12 LangNormCarrier

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))

theorem exists_character_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (i : H ⟶ G) [Mono i.hom.hom]
    (tauH FH : End H) (sigma F : End G) [Finite (fixedPoints k F)]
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
    let a0 := fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
    orderOf a0 ∣ m ∧
    ∃ (b : base k ⟶ H.X) (h : base k ⟶ G.X)
      (hb : pointEnd k FH b = b)
      (hpH : (innerEnd k H b * tauH) ^ m = FH)
      (hpG : (innerEnd k G (pointMap k i b * y0) * sigma) ^ m = F)
      (hh : h⁻¹ * pointEnd k sigma h = pointMap k i b * y0)
      (hf : pointEnd k F h = h),
      twistedProduct (pointEnd k tauH) b m = y⁻¹ ∧
      let aG := fixedAut k G K (innerEnd k G (pointMap k i b * y0) * sigma) F
        (commute_of_power k G (innerEnd k G (pointMap k i b * y0) * sigma) F m hpG)
        (corrected_domain k G K sigma hDomainG (pointMap k i b * y0) h hh)
      ∀ chi : Irr (fixedPoints k F),
        let E := CyclicCharacterStabilizerR12.stabilizer a0 chi
        let d := orderOf a0 / Nat.card E
        0 < d ∧ E.map (Subgroup.zpowers a0).subtype = Subgroup.zpowers (a0 ^ d) ∧
          orderOf (a0 ^ d) = Nat.card E ∧
          Irr.automorphism (a0 ^ d) chi = chi ∧ Irr.automorphism (aG ^ d) chi = chi := by
  let a0 := fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
  refine ⟨orderOf_dvd_of_pow_eq_one
    (fixedAut_power k G K sigma F (commute_of_power k G sigma F m hroot)
      hDomainG m hroot), ?_⟩
  obtain ⟨b, h, hb, hpH, hpG, hh, hf, hn, hconj, _⟩ :=
    GroupSchemeLeviFixedNormalizationR12.exists_fixed_normalization
      K k H G hLang i tauH FH sigma F hDomainH hDomainG y y0 m hm
      hroot hreturnH hreturnG htau hF hy0 hcenter
  let aG := fixedAut k G K (innerEnd k G (pointMap k i b * y0) * sigma) F
    (commute_of_power k G (innerEnd k G (pointMap k i b * y0) * sigma) F m hpG)
    (corrected_domain k G K sigma hDomainG (pointMap k i b * y0) h hh)
  have hab : (MulAut.conj (⟨h, hf⟩ : fixedPoints k F))⁻¹ * a0 *
      MulAut.conj (⟨h, hf⟩ : fixedPoints k F) = aG := hconj
  refine ⟨b, h, hb, hpH, hpG, hh, hf, hn, ?_⟩
  dsimp only
  intro chi
  have hs := CyclicCharacterStabilizerR12.selected_data a0 chi
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_⟩
  exact CyclicCharacterStabilizerR12.selected_corrected_fixed a0 aG
    (⟨h, hf⟩ : fixedPoints k F) hab chi

end Feit.GroupSchemeLeviCharacterNormalizationR12
