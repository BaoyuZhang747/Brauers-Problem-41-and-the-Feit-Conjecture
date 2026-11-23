import Feit.GroupSchemeLeviReturnSeedR34
import Feit.GroupSchemeLangCorrectionR12
import Feit.GroupSchemeLangConjugateR12

/-! Centre-free normalization from the original exact ordered norm.
The SAME Levi correction and Lang witness give both scheme returns and
rationality. No equality of inner automorphisms is cancelled. In the
manuscript's convention the conjugating element u is h inverse. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeLeviExactNormNormalizationR36
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open CyclicAutomorphismAmbient LangNormCarrier

private theorem norm_corrected_mul {X : Type*} [Group X]
    (f : X →* X) (b y : X) (m : ℕ) :
    twistedProduct f (b * y) m =
      twistedProduct (InnerCorrectionPowerR12.corrected f y) b m *
        twistedProduct f y m := by
  induction m with
  | zero => simp [twistedProduct]
  | succ m ih =>
    rw [twistedProduct, ih, iterate_map_mul, twistedProduct,
      InnerCorrectionPowerR12.corrected_iterate, twistedProduct]
    group

variable (K k : Type) [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
variable (H G : Grp (Over (Spec (CommRingCat.of k))))

/-- Exact norm data yields a rational correction without a point-centre premise. -/
theorem exists_exact_norm_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (i : H ⟶ G) [Mono i.hom.hom]
    (tauH FH : End H) (sigma F : End G)
    (hDomainH : FiniteModelSteinbergR11.Domain K k H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (y : base k ⟶ H.X) (y0 : fixedPoints k F) (m : ℕ)
    (hroot : sigma ^ m = F)
    (hnorm : pointMap k i y = twistedProduct (pointEnd k sigma) y0.val m)
    (hreturnH : tauH ^ m = innerEnd k H y * FH)
    (htau : tauH ≫ i = i ≫ (innerEnd k G y0.val * sigma))
    (hF : FH ≫ i = i ≫ F) :
    ∃ (b : base k ⟶ H.X) (h : base k ⟶ G.X),
      twistedProduct (pointEnd k tauH) b m = y⁻¹ ∧
      pointEnd k FH b = b ∧
      (innerEnd k H b * tauH) ^ m = FH ∧
      (innerEnd k G (pointMap k i b * y0.val) * sigma) ^ m = F ∧
      twistedProduct (pointEnd k sigma) (pointMap k i b * y0.val) m = 1 ∧
      h⁻¹ * pointEnd k sigma h = pointMap k i b * y0.val ∧
      pointEnd k F h = h ∧
      (GroupSchemeImageNormalizerR8.innerHom k G h).symm.conj sigma =
        innerEnd k G (pointMap k i b * y0.val) * sigma := by
  obtain ⟨b, hb, hpH, _⟩ := GroupSchemeLangCorrectionR12.exists_correction_of_domain
    k H K hLang tauH FH hDomainH y m hreturnH
  have htauPoint : pointEnd k (innerEnd k G y0.val * sigma) =
      InnerCorrectionPowerR12.corrected (pointEnd k sigma) y0.val := by
    apply MonoidHom.ext
    intro x
    change pointEnd k (innerEnd k G y0.val) (pointEnd k sigma x) = _
    exact innerEnd_point k G y0.val (pointEnd k sigma x)
  have hbG : twistedProduct
      (InnerCorrectionPowerR12.corrected (pointEnd k sigma) y0.val)
      (pointMap k i b) m = (pointMap k i y)⁻¹ := by
    rw [← htauPoint, ← norm_map k i tauH _ htau, hb, map_inv]
  have hnormOne : twistedProduct (pointEnd k sigma)
      (pointMap k i b * y0.val) m = 1 := by
    rw [norm_corrected_mul, hbG, ← hnorm, inv_mul_cancel]
  have hpG : (innerEnd k G (pointMap k i b * y0.val) * sigma) ^ m = F := by
    rw [GroupSchemeInnerCorrectionR12.corrected_power, hnormOne,
      map_one, one_mul, hroot]
  obtain ⟨h, hh⟩ := hLang K k G sigma hDomainG (pointMap k i b * y0.val)
  change h⁻¹ * pointEnd k sigma h = pointMap k i b * y0.val at hh
  have hnormLang := FiniteModelLangNormR11.norm_lang (pointEnd k sigma) m h
  rw [hh, hnormOne, GroupSchemePointEndPowerR11.iterate_apply, hroot] at hnormLang
  have hf : pointEnd k F h = h := by
    change 1 = h⁻¹ * pointEnd k F h at hnormLang
    exact (inv_mul_eq_one.mp hnormLang.symm).symm
  have hcomm : pointEnd k F (pointEnd k sigma h) =
      pointEnd k sigma (pointEnd k F h) := by
    have hi := (Function.iterate_succ_apply (pointEnd k sigma) m h).symm.trans
      (Function.iterate_succ_apply' (pointEnd k sigma) m h)
    simp only [GroupSchemePointEndPowerR11.iterate_apply, hroot] at hi
    exact hi
  have hfixed : pointEnd k F (pointMap k i b * y0.val) =
      pointMap k i b * y0.val := by
    calc
      _ = pointEnd k F (h⁻¹ * pointEnd k sigma h) := congrArg (pointEnd k F) hh.symm
      _ = h⁻¹ * pointEnd k sigma h := by rw [map_mul, map_inv, hcomm, hf]
      _ = pointMap k i b * y0.val := hh
  have hbAmbient : pointEnd k F (pointMap k i b) = pointMap k i b := by
    rw [map_mul, y0.property] at hfixed
    exact mul_right_cancel hfixed
  have hinj : Function.Injective (pointMap k i) := by
    intro x z hxz
    change x ≫ i.hom.hom = z ≫ i.hom.hom at hxz
    exact (cancel_mono i.hom.hom).mp hxz
  exact ⟨b, h, hb, (fixed_iff k i FH F hF hinj b).mp hbAmbient,
    hpH, hpG, hnormOne, hh, hf,
    GroupSchemeLangConjugateR12.lang_conjugate k G sigma _ h hh⟩

/-- The original pair stabilizer supplies the exact norm before normalization. -/
theorem exists_original_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (i : H ⟶ G) [Mono i.hom.hom]
    (tauH FH : End H) (sigma F : End G)
    (hDomainH : FiniteModelSteinbergR11.Domain K k H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
    (m : ℕ) (hroot : sigma ^ m = F) (y0 : fixedPoints k F)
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
          innerEnd k G (pointMap k i b * y0.val) * sigma := by
  change ∀ P : Subgroup (Ambient (fixedAut k G K sigma F
    (commute_of_power k G sigma F m hroot) hDomainG)), _
  intro P hword hnormal
  obtain ⟨y, hnorm, _, hreturnH⟩ :=
    GroupSchemeLeviReturnSeedR34.exists_return_seed K k H G i tauH FH sigma F
      hDomainG m hroot y0 htau hF P hword hnormal
  obtain ⟨b, h, hb, hfix, hpH, hpG, hone, hh, hf, hc⟩ :=
    exists_exact_norm_normalization K k H G hLang i tauH FH sigma F
      hDomainH hDomainG y.val y0 m hroot hnorm hreturnH htau hF
  exact ⟨y, b, h, hnorm, hb, hfix, hpH, hpG, hone, hh, hf, hc⟩

end Feit.GroupSchemeLeviExactNormNormalizationR36
