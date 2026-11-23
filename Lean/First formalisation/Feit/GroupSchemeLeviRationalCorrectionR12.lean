import Feit.GroupSchemeLangCorrectionR12
import Feit.GroupSchemeNormTransportR12
import Feit.GroupSchemeDomainRationalNormalizationR12

/-! The correction is chosen inside the ORIGINAL subgroup scheme and the
SAME element is transported to the ambient group. Both actual return maps,
subgroup rationality and one rational ambient Lang conjugator are proved.
The ambient centre and the original geometric/normalizer data remain explicit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLeviRationalCorrectionR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemeNormTransportR12
open LangNormCarrier

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))

theorem exists_same_levi_correction
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (i : H ⟶ G) [Mono i.hom.hom]
    (tauH FH : End H) (sigma F : End G)
    (hDomainH : FiniteModelSteinbergR11.Domain K k H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (y : base k ⟶ H.X) (y0 : base k ⟶ G.X) (m : ℕ)
    (hroot : sigma ^ m = F)
    (hreturnH : tauH ^ m = innerEnd k H y * FH)
    (hreturnG : (innerEnd k G y0 * sigma) ^ m =
      innerEnd k G (pointMap k i y) * F)
    (htau : tauH ≫ i = i ≫ (innerEnd k G y0 * sigma))
    (hF : FH ≫ i = i ≫ F)
    (hy0 : pointEnd k F y0 = y0)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥) :
    ∃ (b : base k ⟶ H.X) (h : base k ⟶ G.X),
      twistedProduct (pointEnd k tauH) b m = y⁻¹ ∧
      pointEnd k FH b = b ∧
      (innerEnd k H b * tauH) ^ m = FH ∧
      (innerEnd k G (pointMap k i b) * (innerEnd k G y0 * sigma)) ^ m = F ∧
      h⁻¹ * pointEnd k sigma h = pointMap k i b * y0 ∧
      pointEnd k F h = h ∧
      (innerHom k G h).symm.conj sigma =
        innerEnd k G (pointMap k i b) * (innerEnd k G y0 * sigma) := by
  obtain ⟨b, hb, hpowerH, _⟩ := GroupSchemeLangCorrectionR12.exists_correction_of_domain
    k H K hLang tauH FH hDomainH y m hreturnH
  have hnormG : twistedProduct (pointEnd k (innerEnd k G y0 * sigma))
      (pointMap k i b) m = (pointMap k i y)⁻¹ := by
    calc
      _ = pointMap k i (twistedProduct (pointEnd k tauH) b m) :=
        (norm_map k i tauH (innerEnd k G y0 * sigma) htau b m).symm
      _ = pointMap k i (y⁻¹) := congrArg (pointMap k i) hb
      _ = (pointMap k i y)⁻¹ := map_inv (pointMap k i) y
  have hpowerG := GroupSchemeInnerCorrectionR12.corrected_return k G
    (innerEnd k G y0 * sigma) F (pointMap k i y) (pointMap k i b) m hreturnG hnormG
  obtain ⟨⟨_, hbG⟩, h, hh, hfix, hconj⟩ :=
    GroupSchemeDomainRationalNormalizationR12.same_rational_normalization
      K k G hLang sigma F hDomainG (pointMap k i b) y0 m hroot hpowerG hy0 hcenter
  have hinj : Function.Injective (pointMap k i) := by
    intro x z hxz
    change x ≫ i.hom.hom = z ≫ i.hom.hom at hxz
    exact (cancel_mono i.hom.hom).mp hxz
  have hbH := (fixed_iff k i FH F hF hinj b).mp hbG
  exact ⟨b, h, hb, hbH, hpowerH, hpowerG, hh, hfix, hconj⟩

end Feit.GroupSchemeLeviRationalCorrectionR12
