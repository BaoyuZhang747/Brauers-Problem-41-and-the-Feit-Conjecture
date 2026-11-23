import Feit.E6O7PinnedF4WordR44
import Feit.E6O7OriginalRationalSeriesR44

/-! Original positive-fixed-torus O7 attachment. Choose the actual pinned
word's Lang witness once, then transport the SAME chosen Levi, its radical
and the original chi with that witness. The selected pretransport Levi/root
squares and the compatible dual-isogeny/series source for each such h remain
precise inputs. The desired rational parameter series, corrected Levi
squares and full root/graph relation are derived together. In particular
no posttransport chi-series membership is assumed, and no Frobenius
stability of the parabolic radical is imposed.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalSelectedSeriesR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 E6O7GammaFixedLangRootR44
open E6O7PinnedF4WordR44 E6O7SameWitnessLeviTransportR44 VirtualFiberProduct

variable (k : Type) [Field k]
  {G M L U : Grp (Over (Spec (CommRingCat.of k)))}
  (phi : End G) (gamma : Aut G) (P : Pinned k G phi gamma) (w : List Letter)

theorem exists_original_selected_series
    (iM : M ⟶ G)
    (hM : (points k G M iM).range = fixedPoints k ((Aut.toEnd G) gamma))
    (hgamma : iM ≫ gamma.hom = iM)
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (m : ℕ) (FM : End M) (hDomain : FiniteModelSteinbergR11.Domain K k M FM)
    (hFM : iM ≫ phi^m = FM ≫ iM)
    (hcomm : Commute ((Aut.toEnd G) gamma) phi)
    (iL : L ⟶ G) (psiL : End L) (gammaL : Aut L)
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
    (hchi : chi ∈ sourceSeries t) :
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
        (phi^m) gamma h hg m hr) chi ∈ targetSeries (d t) := by
  obtain ⟨h, hh, hg, hr, hc⟩ := P.exists_original_word_root
    M iM hM hgamma K hLang m FM hDomain hFM hcomm w
  obtain ⟨z, hsecond, hIsogeny⟩ := hDualSource h hg hr
  have hseries := E6O7OriginalRationalSeriesR44.same_witness_series
    k (innerEnd k G (P.word w)⁻¹ * phi) (phi^m) gamma h hg m hr
    Fs Ft d z hcenter hFt hd hfirst hsecond sourceSeries targetSeries
    hRational hIsogeny t chi hchi
  exact ⟨h, hg, hr, hh, hc,
    levi_frobenius_square k iL (innerEnd k G (P.word w)⁻¹ * phi) psiL hL h,
    subgroup_graph_square k iL gamma gammaL hgammaL h hg,
    subgroup_graph_square k iU gamma gammaU hgammaU h hg, hseries.2⟩

end Feit.E6O7OriginalSelectedSeriesR44
