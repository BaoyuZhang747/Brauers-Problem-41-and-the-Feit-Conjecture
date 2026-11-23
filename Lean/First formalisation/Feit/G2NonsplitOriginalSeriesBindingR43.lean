import Feit.G2OriginalIsolatedNonsplitR30

/-!
Concrete original nonsplit isolated-series binding. The character is first
given in the actual rational Lusztig series at t, together with its precise
canonical Jordan bijection. Only geometric conjugacy t~s is assumed.
The retained Lang theorem constructs the rational conjugator; the SAME
Jordan family's conjugation covariance transports occurrence to the chosen
standard representative s. The old original G2 endpoint then constructs
the relation for the unchanged chi and full individual stabilizer.

This replaces an assumed occurrence at s by established Jordan-bijection
data at the original t and a geometric-class identification. It does not
claim that Bonnafé alone supplies the finite Jordan or torus dictionaries.
-/
set_option Elab.async false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.G2NonsplitOriginalSeriesBindingR43
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open G2OriginalScalarComplementR28 G2OriginalIsolatedOddR29 G2OriginalIsolatedNonsplitR30
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open G2IsolatedJordanAdapterR30 G2IsolatedFieldParameterR30

/-- Descend the actual geometric representative transporter using the
same connected-centralizer Lang input already used by the native branch. -/
theorem rational_representative {D : Type*} [Group D]
    (F : MulAut D) (s t : fixedSubgroup F) (g : D)
    (hg : g * (s : D) * g⁻¹ = (t : D))
    (hLang : Function.Surjective (lang (centralizerFrobenius F s))) :
    ∃ v : fixedSubgroup F, v * s * v⁻¹ = t := by
  letI : MulAction (ConjAct D) D :=
    (ConjAct.instMulDistribMulAction : MulDistribMulAction (ConjAct D) D).toMulAction
  have hg' : ConjAct.toConjAct g • (s : D) = (t : D) := by
    simpa only [ConjAct.toConjAct_smul] using hg
  obtain ⟨u, hu⟩ := @exists_fixed_transporter
    (ConjAct D) _ D inferInstance (conjugationAut F) F.toEquiv (conjugation_compatible F)
    (s : D) s.property (t : D) t.property (ConjAct.toConjAct g) hg' hLang
  have hfixed : F (ConjAct.ofConjAct (u : ConjAct D)) =
      ConjAct.ofConjAct (u : ConjAct D) := congrArg ConjAct.ofConjAct u.property
  let v : fixedSubgroup F := ⟨ConjAct.ofConjAct (u : ConjAct D), hfixed⟩
  refine ⟨v, Subtype.ext ?_⟩
  change ConjAct.ofConjAct (u : ConjAct D) * (s : D) *
    (ConjAct.ofConjAct (u : ConjAct D))⁻¹ = (t : D)
  simpa only [ConjAct.smul_def] using hu

/-- The original Jordan bijection at t and geometric conjugacy yield
occurrence at the standard representative s, with no change to chi. -/
theorem original_series_occurrence {T D : Type*} [Group T] [Group D]
    (F : MulAut D) (s t : fixedSubgroup F) (phi : MulAut T) (q : ℕ)
    (J : JordanSource s phi q) (g : D)
    (hg : g * (s : D) * g⁻¹ = (t : D))
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (series : Set (Irr T)) (jordan : Fin 3 ≃ series)
    (htrace : ∀ j x, (jordan j).val x = J.character t j x)
    (chi : Irr T) (hchi : chi ∈ series) :
    ∃ i : Fin 3, J.character s i = chi := by
  obtain ⟨v, hv⟩ := rational_representative F s t g hg hLang
  let j := jordan.symm ⟨chi, hchi⟩
  have ht : J.character t j = chi := by
    have he := congrArg Subtype.val (jordan.apply_symm_apply ⟨chi, hchi⟩)
    apply Irr.ext
    intro x
    exact (htrace j x).symm.trans (congrArg (fun psi : Irr T => psi x) he)
  let i := (J.conjugationLabel t v).symm j
  have hc := J.conjugation_character t v hv i
  have hi : J.conjugationLabel t v i = j :=
    (J.conjugationLabel t v).apply_symm_apply j
  rw [hi] at hc
  exact ⟨i, hc.symm.trans ht⟩

theorem original_realization_from_series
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
    (t : fixedSubgroup ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f))
    (geometric : base L ⟶ Gdual.X)
    (hgeometric : geometric * (s : base L ⟶ Gdual.X) * geometric⁻¹ =
      (t : base L ⟶ Gdual.X))
    (series : Set (Irr (fixed (pointEnd L sigma) f)))
    (jordan : Fin 3 ≃ series)
    (htrace : ∀ j x, (jordan j).val x = J.character t j x)
    (chi : Irr (fixed (pointEnd L sigma) f)) (hchi : chi ∈ series)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) f hf)))
    (hBH : BrauerRealisationInput (outer (automorphism (pointEnd L sigma) f hf))) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) f)
      chi.realization (characterStabilizer chi)) := by
  have hocc : ∃ i : Fin 3, J.character s i = chi :=
    original_series_occurrence ((dualPointFrobenius L Gdual sigmaDual hdual) ^ f)
      s t (automorphism (pointEnd L sigma) f hf) (p ^ f) J geometric hgeometric
      hLang series jordan htrace chi hchi
  exact G2OriginalIsolatedNonsplitR30.original_realization p L G sigma f hf
    hq hqmod A Gdual sigmaDual hdual s hs J hJpower hJparameter T0 hT0 n hn g hg
    hLang hLangPower hcard chi hocc hBA hBH

end Feit.G2NonsplitOriginalSeriesBindingR43
