import Feit.ConnectedCentralizerFiniteModelStatementR56
import Feit.FiniteModelSteinbergGeneralR11
import Feit.FiniteModelPointBijectivityR12
import Feit.RationalConjugatorCorrectionR8

/-! The missing same-centralizer connection, reusing the retained group
correction theorem. The finite model here is the one produced for the SAME
full scheme centralizer by the original connected-centralizer caller.

The first theorem pushes an actual Lang solution through the actual closed
inclusion. The second corrects the GIVEN geometric conjugator between two
fixed points. It does not choose another parameter or assume a rational
transporter. The ambient finite model gives point bijectivity, not an inverse
scheme Frobenius. Actual E8/model and original geometric conjugacy remain
application obligations; no classification or source theorem is rebuilt. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalCentralizerRationalConjugacyR56
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open ConnectedCentralizerFiniteModelStatementR56

/-- Lang surjectivity on the literal point centralizer follows from its
SAME full scheme centralizer, restricted Frobenius and actual finite model. -/
theorem centralizer_lang
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (K : Type) [Field K] [IsAlgClosed K]
    (G H : Grp (Over (Spec (CommRingCat.of K))))
    (sigma : End G) (tau : End H) (i : H ⟶ G)
    (hi : IsClosedImmersion i.hom.hom.left)
    (t : base K ⟶ G.X) (hc : IsCentralizer K G H t i)
    (htau : tau ≫ i = i ≫ sigma) (hmodel : HasFiniteModel K H tau) :
    ∀ a : base K ⟶ G.X, a ∈ Subgroup.centralizer {t} →
      ∃ x : base K ⟶ G.X, x ∈ Subgroup.centralizer {t} ∧
        x⁻¹ * pointEnd K sigma x = a := by
  letI := hi
  letI : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  let post : (base K ⟶ H.X) →* (base K ⟶ G.X) :=
    { toFun := fun x => x ≫ i.hom.hom
      map_one' := MonObj.one_comp _
      map_mul' := fun x y => MonObj.mul_comp x y _ }
  have hbase : baseMap K (base K) = 𝟙 (base K) := by
    apply Over.OverMorphism.ext
    rfl
  have hcov (x : base K ⟶ H.X) :
      pointEnd K sigma (post x) = post (pointEnd K tau x) := by
    have he := congrArg (fun f : H ⟶ G => x ≫ f.hom.hom) htau
    change x ≫ (tau.hom.hom ≫ i.hom.hom) =
      x ≫ (i.hom.hom ≫ sigma.hom.hom) at he
    change (x ≫ i.hom.hom) ≫ sigma.hom.hom =
      (x ≫ tau.hom.hom) ≫ i.hom.hom
    simpa only [Category.assoc] using he.symm
  have hmem (x : base K ⟶ H.X) : post x ∈ Subgroup.centralizer {t} := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hcomm : Commute (post x) (baseMap K (base K) ≫ t) := by
      apply (hc (base K) (post x)).mpr
      refine ⟨x, rfl, ?_⟩
      intro y hy
      exact (cancel_mono i.hom.hom).mp hy
    rw [hbase, Category.id_comp] at hcomm
    exact hcomm.eq
  intro a ha
  have hacomm : Commute a (baseMap K (base K) ≫ t) := by
    rw [hbase, Category.id_comp]
    exact Subgroup.mem_centralizer_singleton_iff.mp ha
  obtain ⟨aH, haH, _⟩ := (hc (base K) a).mp hacomm
  rcases hmodel with ⟨kH, fieldH, finiteH, algebraH, hH⟩
  letI : Field kH := fieldH
  letI : Fintype kH := finiteH
  letI : Algebra kH K := algebraH
  obtain ⟨xH, hxH⟩ := hLang kH K H tau hH aH
  change xH⁻¹ * pointEnd K tau xH = aH at hxH
  refine ⟨post xH, hmem xH, ?_⟩
  calc
    (post xH)⁻¹ * pointEnd K sigma (post xH) =
        (post xH)⁻¹ * post (pointEnd K tau xH) := by rw [hcov]
    _ = post (xH⁻¹ * pointEnd K tau xH) := by rw [map_mul, map_inv]
    _ = a := by rw [hxH]; exact haH

/-- Correct the GIVEN geometric transporter without changing its target.
The R8 correction proof is reused at P=Q=1. -/
theorem exists_fixed_conjugator
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (k K : Type) [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosed K]
    (G H : Grp (Over (Spec (CommRingCat.of K))))
    (sigma : End G) (tau : End H) (i : H ⟶ G)
    (hDomain : FiniteModelSteinbergR11.Domain k K G sigma)
    (hi : IsClosedImmersion i.hom.hom.left)
    (s : base K ⟶ G.X) (hc : IsCentralizer K G H s i)
    (htau : tau ≫ i = i ≫ sigma) (hmodel : HasFiniteModel K H tau)
    (g : base K ⟶ G.X) (hs : pointEnd K sigma s = s)
    (hg : pointEnd K sigma (g * s * g⁻¹) = g * s * g⁻¹) :
    ∃ r : base K ⟶ G.X,
      pointEnd K sigma r = r ∧ r * s * r⁻¹ = g * s * g⁻¹ := by
  let A : MulAut (base K ⟶ G.X) := MulEquiv.ofBijective (pointEnd K sigma)
    (FiniteModelPointBijectivityR12.point_bijective k K G sigma hDomain)
  have hA (x : base K ⟶ G.X) : A x = pointEnd K sigma x := rfl
  have hs' : (1 : base K ⟶ G.X) * A s * 1⁻¹ = s := by
    simpa only [one_mul, inv_one, mul_one, hA] using hs
  have hg' : (1 : base K ⟶ G.X) * A (g * s * g⁻¹) * 1⁻¹ = g * s * g⁻¹ := by
    simpa only [one_mul, inv_one, mul_one, hA] using hg
  have hL : ∀ a : base K ⟶ G.X, a ∈ Subgroup.centralizer {s} →
      ∃ x : base K ⟶ G.X, x ∈ Subgroup.centralizer {s} ∧
        x⁻¹ * ((1 : base K ⟶ G.X) * A x * 1⁻¹) = a := by
    simpa only [one_mul, inv_one, mul_one, hA] using
      centralizer_lang hLang K G H sigma tau i hi s hc htau hmodel
  obtain ⟨r, hr, hfixed⟩ :=
    RationalConjugatorCorrectionR8.exists_corrected A 1 1 g s hs' hg' hL
  exact ⟨r, by simpa only [one_mul, mul_one, hA] using hfixed, hr⟩

end Feit.E8OriginalCentralizerRationalConjugacyR56
