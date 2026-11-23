import Feit.G2OrderTwoOriginalSeriesBindingR44

/-!
Original order-two G2 HC occurrence from canonical scalar products.
For each actual nontrivial quadratic torus character, SV Eq.4.1 with split
w1=1 identifies the original scalar product with that of the SAME canonical
unipotent label in the split A1 x A1 centralizer. The centralizer principal
series has multiplicities1 (relative Weyl group C2 x C2). This derives every
occurrence field of the old HeckeSource, before the existing full-End/Hom
argument constructs the extension and relation for the original chi.

The centralizer multiplicities are a consequence of the published HC/Hom
correspondence and ordinary abelian Weyl degrees. They are not the four
centralizer character degrees1,q,q,q^2, and no distinct-degree argument is
used. The exact original torus pairing and canonical scalar-product source
remain precise cited inputs; no original occurrence is assumed.
-/
noncomputable section
set_option Elab.async false
namespace Feit.G2OrderTwoOriginalHCSourceR44
open CyclicAutomorphismAmbient G2OrderTwoOriginalCallerR31

/-- Construct the original HC source from canonical centralizer scalar
products; its original occurrence field is proved here. -/
def heckeSource {S Ddual K : Type} [Group S] [Finite S] [Group Ddual]
    [Group K] [Fintype K] {phi : MulAut S}
    (D : QuadraticBorelData phi) (s : Ddual)
    (J : G2OrderTwoJordanRationalityR30.Source (T := S) s)
    (W : Type) [CommGroup W]
    (unipotent : (Fin 2 × Fin 2) → Irr K)
    (centralInduction : Fin 3 → K → ℂ)
    (hscalar : ∀ i j, characterInnerProduct (J.character j : S → ℂ)
      (inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ))) =
      characterInnerProduct (unipotent j : K → ℂ) (centralInduction i))
    (hcentral : ∀ i j,
      characterInnerProduct (unipotent j : K → ℂ) (centralInduction i) = 1)
    (hmodel : ∀ i j (psi : MulAut S) (V : Type)
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (mu : Representation ℂ (Ambient psi) V),
      (∀ g, mu.character (SemidirectProduct.inl g) =
        inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ)) g) →
      characterInnerProduct (J.character j : S → ℂ)
        (inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ))) ≠ 0 →
      Nonempty (FullHeckeModel psi (J.character j) mu W)) :
    HeckeSource D s J W where
  occurrence i j := by rw [hscalar, hcentral]; exact one_ne_zero
  modelTransport := hmodel

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 LangFixedTransporterR3 G2IsolatedRationalInversionR30
open G2OrderTwoOriginalSeriesBindingR44

theorem original_realization_from_scalar_source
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
    (W : Type) [CommGroup W]
    (K : Type) [Group K] [Fintype K]
    (unipotent : (Fin 2 × Fin 2) → Irr K)
    (centralInduction : Fin 3 → K → ℂ)
    (hscalar : ∀ i j, characterInnerProduct (J.character j : fixed (pointEnd L sigma) r → ℂ)
      (inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ))) =
      characterInnerProduct (unipotent j : K → ℂ) (centralInduction i))
    (hcentral : ∀ i j,
      characterInnerProduct (unipotent j : K → ℂ) (centralInduction i) = 1)
    (hmodel : ∀ i j (psi : MulAut (fixed (pointEnd L sigma) r)) (V : Type)
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (mu : Representation ℂ (Ambient psi) V),
      (∀ g, mu.character (SemidirectProduct.inl g) =
        inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ)) g) →
      characterInnerProduct (J.character j : fixed (pointEnd L sigma) r → ℂ)
        (inducedCharacterFunction D.B (fun b => (borelCharacter D i b : ℂ))) ≠ 0 →
      Nonempty (FullHeckeModel psi (J.character j) mu W))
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
  let H := heckeSource D s J W unipotent centralInduction hscalar hcentral hmodel
  exact G2OrderTwoOriginalSeriesBindingR44.original_realization_from_series
    p L G sigma f r hr hperiod hq A D Gdual sigmaDual hdual s hs J W H hcard
    t g hg hLang series hseries jordan htrace chi hchi hBA hBH

end Feit.G2OrderTwoOriginalHCSourceR44
