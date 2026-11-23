import Feit.G2OrderTwoOriginalCallerR31
import Feit.G2NonsplitOriginalSeriesBindingR43

/-!
Original order-two G2 series binding. The original character is supplied in
the rational Lusztig series at t, rather than as a chosen-label occurrence
at s. Geometric conjugacy and the precise connected-centralizer Lang input
produce a rational transporter. Rational conjugacy invariance of Lusztig
series and the canonical four-label Jordan bijection then identify the
unchanged character with the retained original order-two construction.

The series invariance and canonical bijection are precise established
background inputs, separate from the original HC/Hecke source dictionary.
No relation, extension, rationality, or chosen-s occurrence is assumed.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.G2OrderTwoOriginalSeriesBindingR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open G2OrderTwoOriginalCallerR31

private theorem power_apply {D : Type*} [Group D] (sigma : D →* D)
    (hbij : Function.Bijective sigma) (f : ℕ) (x : D) :
    (MulEquiv.ofBijective sigma hbij ^ f) x = sigma^[f] x := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [pow_succ']
    change sigma ((MulEquiv.ofBijective sigma hbij ^ f) x) = sigma^[f + 1] x
    rw [ih, Function.iterate_succ_apply']

/-- The two retained fixed-point presentations identify the same points. -/
def fixedPowerEquiv {D : Type*} [Group D] (sigma : D →* D)
    (hbij : Function.Bijective sigma) (f : ℕ) :
    fixed sigma f ≃* fixedSubgroup (MulEquiv.ofBijective sigma hbij ^ f) where
  toFun x := ⟨x.val, (power_apply sigma hbij f x.val).trans x.property⟩
  invFun x := ⟨x.val, (power_apply sigma hbij f x.val).symm.trans x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The original rational series membership supplies the selected label;
the rational representative is constructed from geometric conjugacy. -/
theorem original_series_occurrence {T D : Type*} [Group T] [Group D]
    (sigma : D →* D) (hbij : Function.Bijective sigma) (f : ℕ)
    (s t : fixed sigma f) (g : D)
    (hg : g * (s : D) * g⁻¹ = (t : D))
    (hLang : Function.Surjective (lang (centralizerFrobenius
      (MulEquiv.ofBijective sigma hbij ^ f) (fixedPowerEquiv sigma hbij f s))))
    (series : fixed sigma f → Set (Irr T))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (J : G2OrderTwoJordanRationalityR30.Source (T := T) s)
    (jordan : (Fin 2 × Fin 2) ≃ series s)
    (htrace : ∀ j x, (jordan j).val x = J.character j x)
    (chi : Irr T) (hchi : chi ∈ series t) :
    ∃ j : Fin 2 × Fin 2, J.character j = chi := by
  let e := fixedPowerEquiv sigma hbij f
  obtain ⟨v, hv⟩ := G2NonsplitOriginalSeriesBindingR43.rational_representative
    (MulEquiv.ofBijective sigma hbij ^ f) (e s) (e t) g hg hLang
  have hv' : e.symm v * s * (e.symm v)⁻¹ = t := by
    apply e.injective
    simpa only [map_mul, map_inv, e.apply_symm_apply] using hv
  have hsame : series t = series s := by rw [← hv', hseries]
  have hchi' : chi ∈ series s := hsame ▸ hchi
  let j := jordan.symm ⟨chi, hchi'⟩
  refine ⟨j, ?_⟩
  have he := congrArg Subtype.val (jordan.apply_symm_apply ⟨chi, hchi'⟩)
  apply Irr.ext
  intro x
  exact (htrace j x).symm.trans (congrArg (fun psi : Irr T => psi x) he)

theorem original_realization_from_series
    (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r)
    (hperiod : (p = 3 ∧ r = 2 * f) ∨ (p ≠ 3 ∧ r = f))
    [Fintype (fixed (pointEnd L sigma) r)] (hq : 3 ≤ p ^ f)
    (A : G2OriginalIsolatedOddR29.FieldRecognition
      (automorphism (pointEnd L sigma) r hr) r)
    (D : QuadraticBorelData (automorphism (pointEnd L sigma) r hr))
    (Gdual : Grp (Over (Spec (CommRingCat.of L)))) (sigmaDual : End Gdual)
    (hdual : Function.Bijective (pointEnd L sigmaDual))
    (s : fixed (pointEnd L sigmaDual) f) (hs : orderOf s = 2)
    (J : G2OrderTwoJordanRationalityR30.Source
      (T := fixed (pointEnd L sigma) r) s)
    (W : Type) [CommGroup W] (H : HeckeSource D s J W)
    (hcard : Nat.card (fixed (pointEnd L sigma) r) =
      (p ^ f) ^ 6 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 6 - 1))
    (t : fixed (pointEnd L sigmaDual) f)
    (g : base L ⟶ Gdual.X)
    (hg : g * (s : base L ⟶ Gdual.X) * g⁻¹ = (t : base L ⟶ Gdual.X))
    (hLang : Function.Surjective (lang (centralizerFrobenius
      (MulEquiv.ofBijective (pointEnd L sigmaDual) hdual ^ f)
      (fixedPowerEquiv (pointEnd L sigmaDual) hdual f s))))
    (series : fixed (pointEnd L sigmaDual) f → Set (Irr (fixed (pointEnd L sigma) r)))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (jordan : (Fin 2 × Fin 2) ≃ series s)
    (htrace : ∀ j x, (jordan j).val x = J.character j x)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi ∈ series t)
    (hBA : BrauerRealisationInput (Ambient
      (automorphism (pointEnd L sigma) r hr ^
        (orderOf (automorphism (pointEnd L sigma) r hr) /
          Nat.card (CyclicCharacterStabilizerR12.stabilizer
            (automorphism (pointEnd L sigma) r hr) chi)))))
    (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer
      (automorphism (pointEnd L sigma) r hr ^
        (orderOf (automorphism (pointEnd L sigma) r hr) /
          Nat.card (CyclicCharacterStabilizerR12.stabilizer
            (automorphism (pointEnd L sigma) r hr) chi))))) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) r)
      chi.realization (characterStabilizer chi)) := by
  have hocc : ∃ j : Fin 2 × Fin 2, J.character j = chi :=
    original_series_occurrence (pointEnd L sigmaDual) hdual f s t g hg hLang
      series hseries J jordan htrace chi hchi
  exact G2OrderTwoOriginalCallerR31.original_realization p L G sigma f r hr
    hperiod hq A D Gdual sigmaDual s hs J W H hcard chi hocc hBA hBH

end Feit.G2OrderTwoOriginalSeriesBindingR44
