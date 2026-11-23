import Feit.GroupSchemeLeviExactNormNormalizationR36

/-! The same original Levi correction normalizes the regular embedding.
The exact ordered norm is transported through the actual group-scheme
inclusion. The regular root is then a scheme equality, never an inference
from equality of inner automorphisms or from equality on field points. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLeviRegularNormalizationR36
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open CyclicAutomorphismAmbient LangNormCarrier

variable (K k : Type) [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
variable (H G R : Grp (Over (Spec (CommRingCat.of k))))

/-- Preserve the original witnesses and derive the full regular scheme return. -/
theorem exists_original_regular_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (i : H ⟶ G) [Mono i.hom.hom] (j : G ⟶ R)
    (tauH FH : End H) (sigma F : End G) (sigmaR FR : End R)
    (hDomainH : FiniteModelSteinbergR11.Domain K k H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (m : ℕ) (hroot : sigma ^ m = F) (hrootR : sigmaR ^ m = FR)
    (hj : sigma ≫ j = j ≫ sigmaR) (y0 : fixedPoints k F)
    (htau : tauH ≫ i = i ≫ (innerEnd k G y0.val * sigma))
    (hF : FH ≫ i = i ≫ F) :
    let a0 := fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
    ∀ (P : Subgroup (Ambient a0)),
      (⟨y0, generatorAut a0⟩ : Ambient a0) ∈ P →
      (∀ z : fixedPoints k F, (SemidirectProduct.inl z : Ambient a0) ∈ P →
        z ∈ (fixedMap k i FH F hF).range) →
      ∃ (y : fixedPoints k FH) (b : base k ⟶ H.X) (h : base k ⟶ G.X),
        pointMap k i y.val = twistedProduct (pointEnd k sigma) y0.val m ∧
        twistedProduct (pointEnd k tauH) b m = y.val⁻¹ ∧
        pointEnd k FH b = b ∧
        (innerEnd k H b * tauH) ^ m = FH ∧
        (innerEnd k G (pointMap k i b * y0.val) * sigma) ^ m = F ∧
        twistedProduct (pointEnd k sigma) (pointMap k i b * y0.val) m = 1 ∧
        h⁻¹ * pointEnd k sigma h = pointMap k i b * y0.val ∧
        pointEnd k F h = h ∧
        (GroupSchemeImageNormalizerR8.innerHom k G h).symm.conj sigma =
          innerEnd k G (pointMap k i b * y0.val) * sigma ∧
        twistedProduct (pointEnd k sigmaR)
          (pointMap k j (pointMap k i b * y0.val)) m = 1 ∧
        (innerEnd k R (pointMap k j (pointMap k i b * y0.val)) * sigmaR) ^ m = FR := by
  change ∀ P : Subgroup (Ambient (fixedAut k G K sigma F
    (commute_of_power k G sigma F m hroot) hDomainG)), _
  intro P hword hnormal
  obtain ⟨y, b, h, hy, hb, hfix, hpH, hpG, hone, hh, hf, hc⟩ :=
    GroupSchemeLeviExactNormNormalizationR36.exists_original_normalization
      K k H G hLang i tauH FH sigma F hDomainH hDomainG
      m hroot y0 htau hF P hword hnormal
  have honeR : twistedProduct (pointEnd k sigmaR)
      (pointMap k j (pointMap k i b * y0.val)) m = 1 := by
    rw [← norm_map k j sigma sigmaR hj, hone, map_one]
  refine ⟨y, b, h, hy, hb, hfix, hpH, hpG, hone, hh, hf, hc, honeR, ?_⟩
  rw [GroupSchemeInnerCorrectionR12.corrected_power, honeR,
    map_one, one_mul, hrootR]

end Feit.GroupSchemeLeviRegularNormalizationR36
