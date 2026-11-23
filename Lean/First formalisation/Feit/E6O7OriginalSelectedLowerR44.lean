import Feit.E6O7OriginalLowerSelectionR44

/-! Actual same-witness composition for the TWISTED positive-fixed-torus
E6 route. The pinned-word producer chooses h once; original-chi rational
series transport then feeds the signed ordinary DL selection on the
chosen Levi. The lower character lives on the literal transported fixed
subgroup, with its value field and bare uniqueness derived. The selected
cocharacter/root and precise universal DL/duality source bindings remain
explicit. This is not the split route with a nontrivial graph automorphism.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalSelectedLowerR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 E6O7GammaFixedLangRootR44
open E6O7PinnedF4WordR44 E6O7SameWitnessLeviTransportR44 VirtualFiberProduct

variable (k : Type) [Field k]
  {G M L U : Grp (Over (Spec (CommRingCat.of k)))}
  (phi : End G) (gamma : Aut G) (P : Pinned k G phi gamma) (w : List Letter)

theorem exists_original_selected_lower
    (iM : M ⟶ G)
    (hM : (points k G M iM).range = fixedPoints k ((Aut.toEnd G) gamma))
    (hgamma : iM ≫ gamma.hom = iM)
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (m : ℕ) (FM : End M) (hDomain : FiniteModelSteinbergR11.Domain K k M FM)
    (hFM : iM ≫ phi^m = FM ≫ iM)
    (hcomm : Commute ((Aut.toEnd G) gamma) phi)
    (iL : L ⟶ G) [Mono iL.hom.hom] (psiL : End L) (gammaL : Aut L)
    (hL : iL ≫ (innerEnd k G (P.word w)⁻¹ * phi) = psiL ≫ iL)
    (hgammaL : iL ≫ gamma.hom = gammaL.hom ≫ iL)
    (iU : U ⟶ G) (gammaU : Aut U) (hgammaU : iU ≫ gamma.hom = gammaU.hom ≫ iU)
    {D : Type} [Group D] (Fs Ft d : D →* D)
    (hcenter : Subgroup.center D = ⊥) (hFt : Function.Surjective Ft)
    (hd : Function.Surjective d) (hfirst : Function.Semiconj (d : D → D) Fs Ft)
    (sourceSeries : D → Set (Irr (fixedPoints k ((Aut.toEnd G) gamma * phi^m))))
    (targetSeries : D → Set (Irr (fixedPoints k
      ((Aut.toEnd G) gamma * (innerEnd k G (P.word w)⁻¹ * phi)^m))))
    (hRational : ∀ u : D, Ft u = u → ∀ t : D,
      targetSeries (u * t * u⁻¹) = targetSeries t)
    (hDualSource : ∀ (h : base k ⟶ G.X) (hg : pointAut k gamma h = h)
      (hr : ((innerHom k G h).conj (innerEnd k G (P.word w)⁻¹ * phi))^m = phi^m),
      ∃ z : D, Function.Semiconj (fun x => z * d x * z⁻¹) Fs Ft ∧
        ∀ (t : D) (chi : Irr (fixedPoints k ((Aut.toEnd G) gamma * phi^m))),
          chi ∈ sourceSeries t →
          pullbackIrr (twistedFixedEquiv k (innerEnd k G (P.word w)⁻¹ * phi)
            (phi^m) gamma h hg m hr) chi ∈ targetSeries (z * d t * z⁻¹))
    (t : D) (chi : Irr (fixedPoints k ((Aut.toEnd G) gamma * phi^m)))
    (hchi : chi ∈ sourceSeries t)
    [Finite (fixedPoints k ((Aut.toEnd G) gamma * (innerEnd k G (P.word w)⁻¹ * phi)^m))]
    [Finite (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m))]
    (R : (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m) → cyclotomicClosure)
      →ₗ[cyclotomicClosure]
      (fixedPoints k ((Aut.toEnd G) gamma * (innerEnd k G (P.word w)⁻¹ * phi)^m) → cyclotomicClosure))
    (lowerSeries : Set (Irr (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m)))) (s : ℕ)
    (hDL : ∀ xi : Irr (fixedPoints k ((Aut.toEnd G) gamma * (innerEnd k G (P.word w)⁻¹ * phi)^m)),
      xi ∈ targetSeries (d t) →
      ∃! theta : Irr (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m)),
        theta ∈ lowerSeries ∧ ∀ x, xi x = ((-1 : cyclotomicClosure)^s * R theta.closureValue x : ℂ))
    (hGalois : ∀ theta : Irr (fixedPoints k ((Aut.toEnd L) gammaL * psiL^m)),
      theta ∈ lowerSeries → ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) x,
        R (fun y => tau (theta.closureValue y)) x = tau (R theta.closureValue x)) :
    ∃ (h : base k ⟶ G.X) (hg : pointAut k gamma h = h)
      (hr : ((innerHom k G h).conj (innerEnd k G (P.word w)⁻¹ * phi))^m = phi^m),
      h⁻¹ * pointEnd k (phi^m) h = (P.word w)⁻¹^m ∧
      Commute ((innerHom k G h).conj (innerEnd k G (P.word w)⁻¹ * phi))
        ((Aut.toEnd G) gamma) ∧
      (iL ≫ (innerHom k G h).hom) ≫
          (innerHom k G h).conj (innerEnd k G (P.word w)⁻¹ * phi) =
        psiL ≫ (iL ≫ (innerHom k G h).hom) ∧
      (iL ≫ (innerHom k G h).hom) ≫ gamma.hom =
        gammaL.hom ≫ (iL ≫ (innerHom k G h).hom) ∧
      (iU ≫ (innerHom k G h).hom) ≫ gamma.hom =
        gammaU.hom ≫ (iU ≫ (innerHom k G h).hom) ∧
      pullbackIrr (twistedFixedEquiv k (innerEnd k G (P.word w)⁻¹ * phi)
        (phi^m) gamma h hg m hr) chi ∈ targetSeries (d t) ∧
      ∃ beta : Irr (E6O7OriginalLowerGroupR44.originalLowerMap k iL (innerEnd k G (P.word w)⁻¹ * phi) psiL gamma gammaL hL hgammaL (phi^m) h hg m hr).range,
        pullbackIrr (E6O7OriginalLowerGroupR44.originalLowerEquiv k iL (innerEnd k G (P.word w)⁻¹ * phi) psiL gamma gammaL hL hgammaL (phi^m) h hg m hr) beta ∈ lowerSeries ∧
        (∀ x, chi ((twistedFixedEquiv k (innerEnd k G (P.word w)⁻¹ * phi) (phi^m) gamma h hg m hr) x) =
          ((-1 : cyclotomicClosure)^s * R (pullbackIrr (E6O7OriginalLowerGroupR44.originalLowerEquiv k iL (innerEnd k G (P.word w)⁻¹ * phi) psiL gamma gammaL hL hgammaL (phi^m) h hg m hr) beta).closureValue x : ℂ)) ∧
        chi.field ≤ beta.field ∧
        (∀ beta' : Irr (E6O7OriginalLowerGroupR44.originalLowerMap k iL (innerEnd k G (P.word w)⁻¹ * phi) psiL gamma gammaL hL hgammaL (phi^m) h hg m hr).range,
          pullbackIrr (E6O7OriginalLowerGroupR44.originalLowerEquiv k iL (innerEnd k G (P.word w)⁻¹ * phi) psiL gamma gammaL hL hgammaL (phi^m) h hg m hr) beta' ∈ lowerSeries →
          (∀ x, chi ((twistedFixedEquiv k (innerEnd k G (P.word w)⁻¹ * phi) (phi^m) gamma h hg m hr) x) =
            ((-1 : cyclotomicClosure)^s * R (pullbackIrr (E6O7OriginalLowerGroupR44.originalLowerEquiv k iL (innerEnd k G (P.word w)⁻¹ * phi) psiL gamma gammaL hL hgammaL (phi^m) h hg m hr) beta').closureValue x : ℂ)) →
          beta' = beta) := by
  obtain ⟨h, hg, hr, hlang, hcommute, hLevi, hLeviGraph, hRadicalGraph, hseries⟩ :=
    E6O7OriginalSelectedSeriesR44.exists_original_selected_series
      k phi gamma P w iM hM hgamma K hLang m FM hDomain hFM hcomm
      iL psiL gammaL hL hgammaL iU gammaU hgammaU Fs Ft d hcenter hFt hd hfirst
      sourceSeries targetSeries hRational hDualSource t chi hchi
  obtain ⟨beta, hbeta, hsigned, hfield, hunique⟩ :=
    E6O7OriginalLowerSelectionR44.exists_original_lower
      k iL (innerEnd k G (P.word w)⁻¹ * phi) psiL gamma gammaL hL hgammaL (phi^m) h hg m hr R (targetSeries (d t)) lowerSeries s hDL hGalois chi hseries
  exact ⟨h, hg, hr, hlang, hcommute, hLevi, hLeviGraph, hRadicalGraph, hseries,
    beta, hbeta, hsigned, hfield, hunique⟩

end Feit.E6O7OriginalSelectedLowerR44
