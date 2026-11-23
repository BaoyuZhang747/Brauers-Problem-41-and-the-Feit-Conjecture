import Feit.G2IsolatedJordanAdapterR30
import Feit.G2IsolatedFieldParameterR30

/-! The original nonsplit isolated G2 branch. The dual point Frobenius, its
fixed parameter and the SAME standard split torus are literal source objects.
The longest-on-torus and ordinary-Frobenius-on-torus formulas construct both
geometric transporters. Lang supplies their rational forms; Jordan covariance
then supplies rationality and field invariance before the existing extension
and matched-pair construction is applied. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OriginalIsolatedNonsplitR30
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open G2OriginalScalarComplementR28 G2OriginalIsolatedOddR29
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open G2IsolatedJordanAdapterR30 G2IsolatedFieldParameterR30

def dualPointFrobenius (L : Type) [Field L]
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual)) :
    MulAut (base L ⟶ Gdual.X) :=
  MulEquiv.ofBijective (pointEnd L sigmaDual) hdual

@[simp] theorem dualPointFrobenius_apply (L : Type) [Field L]
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual)) (x : base L ⟶ Gdual.X) :
    dualPointFrobenius L Gdual sigmaDual hdual x = pointEnd L sigmaDual x := rfl

theorem original_realization
    (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed (pointEnd L sigma) f)]
    (hq : 3 ≤ p ^ f) (hqmod : p ^ f % 3 = 2)
    (A : FieldRecognition (automorphism (pointEnd L sigma) f hf) f)
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (s : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
    (hs : orderOf s = 3)
    (J : JordanSource s (automorphism (pointEnd L sigma) f hf) (p ^ f))
    (hJpower : J.fieldPower = p)
    (hJparameter : J.fieldParameter = fieldParameter
      ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)
      (dualPointFrobenius L Gdual sigmaDual hdual)
      (power_commutes (dualPointFrobenius L Gdual sigmaDual hdual) f) s)
    (T0 : Subgroup (base L ⟶ Gdual.X))
    (hT0 : ∀ t : T0, dualPointFrobenius L Gdual sigmaDual hdual (t : base L ⟶ Gdual.X) =
      (t : base L ⟶ Gdual.X) ^ p)
    (n : base L ⟶ Gdual.X)
    (hn : ∀ t : T0, n * (t : base L ⟶ Gdual.X) * n⁻¹ = (t : base L ⟶ Gdual.X)⁻¹)
    (g : base L ⟶ Gdual.X) (hg : g * (s : base L ⟶ Gdual.X) * g⁻¹ ∈ T0)
    (hLang : Function.Surjective (lang (centralizerFrobenius
      ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) s)))
    (hLangPower : Function.Surjective (lang (centralizerFrobenius
      ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f) (s ^ p))))
    (hcard : Nat.card (fixed (pointEnd L sigma) f) =
      (p ^ f) ^ 6 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 6 - 1))
    (chi : Irr (fixed (pointEnd L sigma) f))
    (hchi : ∃ i : Fin 3, J.character s i = chi)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) f hf)))
    (hBH : BrauerRealisationInput (outer (automorphism (pointEnd L sigma) f hf))) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) f)
      chi.realization (characterStabilizer chi)) := by
  let psi := dualPointFrobenius L Gdual sigmaDual hdual
  let F := psi ^ f
  let phi := automorphism (pointEnd L sigma) f hf
  have hq2 : 2 ≤ p ^ f := by omega
  have hw : (g⁻¹ * n * g) * (s : base L ⟶ Gdual.X) * (g⁻¹ * n * g)⁻¹ =
      (s : base L ⟶ Gdual.X)⁻¹ := geometric_inverter T0 n hn (s : base L ⟶ Gdual.X) g hg
  have hparameter : ∃ v : fixedSubgroup F,
      v * (s ^ J.fieldPower) * v⁻¹ = J.fieldParameter := by
    rw [hJpower, hJparameter]
    exact exists_rational_transporter F psi (power_commutes psi f) p T0 hT0 s g hg hLangPower
  let J0 : NonsplitJordanRecognition phi :=
    recognition F s hs phi (p ^ f) hq2 J (g⁻¹ * n * g) hw hLang hparameter
  have hchi0 : ∃ i : Fin 3, J0.character i = chi := by
    simpa only [J0, recognition_character] using hchi
  exact G2OriginalIsolatedOddR29.original_realization p L G sigma f hf hq hqmod A
    J0 hcard chi hchi0 hBA hBH

end Feit.G2OriginalIsolatedNonsplitR30
