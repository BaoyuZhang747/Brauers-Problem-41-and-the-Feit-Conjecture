import Feit.E6O7SameWitnessLeviTransportR44
import Feit.CenterFreeEndomorphismRationalityR12
import Feit.VirtualFiberProductTransport

/-! Original O7 rational-dual-choice deduction. Ruhstorfer Definition 2.11,
Remark 2.12 and Lemma 2.23 supply compatible dual isogenies and rational
series covariance. Two compatible choices differ by an inner correction;
we prove that correction rational in the adjoint dual point group, and
therefore use the manuscript's chosen dual map rather than an arbitrary
choice returned by the source theorem. The primal map is the SAME Int(h)
used for the selected Levi and finite-group transport. Actual duality and
the chosen Levi/parameter remain explicit source bindings.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalRationalSeriesR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open E6O7SameWitnessLeviTransportR44 VirtualFiberProduct

variable {D : Type} [Group D]

/-- Both choices intertwine the actual source/target endomorphisms. -/
theorem compatible_correction_fixed (Fs Ft d : D →* D) (z : D)
    (hcenter : Subgroup.center D = ⊥) (hFt : Function.Surjective Ft)
    (hd : Function.Surjective d)
    (hfirst : Function.Semiconj (d : D → D) Fs Ft)
    (hsecond : Function.Semiconj (fun x => z * d x * z⁻¹) Fs Ft) :
    Ft z = z := by
  apply CenterFreeEndomorphismRationalityR12.fixed_of_inner_commute Ft z hcenter hFt
  intro x
  obtain ⟨y, rfl⟩ := hd x
  exact (hsecond y).symm.trans
    (congrArg (fun t : D => z * t * z⁻¹) (hfirst y))

variable (k : Type) [Field k] {G : Grp (Over (Spec (CommRingCat.of k)))}

/-- Raw series covariance for the other compatible dual choice descends
to the desired choice using its derived rational inner correction. -/
theorem same_witness_series (psi F : End G) (gamma : Aut G)
    (h : base k ⟶ G.X) (hh : pointAut k gamma h = h) (m : ℕ)
    (hroot : ((GroupSchemeImageNormalizerR8.innerHom k G h).conj psi)^m = F)
    (Fs Ft d : D →* D) (z : D)
    (hcenter : Subgroup.center D = ⊥) (hFt : Function.Surjective Ft)
    (hd : Function.Surjective d)
    (hfirst : Function.Semiconj (d : D → D) Fs Ft)
    (hsecond : Function.Semiconj (fun x => z * d x * z⁻¹) Fs Ft)
    (sourceSeries : D → Set (Irr (fixedPoints k ((Aut.toEnd G) gamma * F))))
    (targetSeries : D → Set (Irr (fixedPoints k ((Aut.toEnd G) gamma * psi^m))))
    (hRational : ∀ u : D, Ft u = u → ∀ t : D,
      targetSeries (u * t * u⁻¹) = targetSeries t)
    (hIsogeny : ∀ (t : D) (chi : Irr (fixedPoints k ((Aut.toEnd G) gamma * F))),
      chi ∈ sourceSeries t →
      pullbackIrr (twistedFixedEquiv k psi F gamma h hh m hroot) chi ∈
        targetSeries (z * d t * z⁻¹))
    (t : D) (chi : Irr (fixedPoints k ((Aut.toEnd G) gamma * F)))
    (hchi : chi ∈ sourceSeries t) :
    Ft z = z ∧
      pullbackIrr (twistedFixedEquiv k psi F gamma h hh m hroot) chi ∈
        targetSeries (d t) := by
  have hz := compatible_correction_fixed Fs Ft d z hcenter hFt hd hfirst hsecond
  refine ⟨hz, ?_⟩
  have hm := hIsogeny t chi hchi
  rwa [hRational z hz (d t)] at hm

end Feit.E6O7OriginalRationalSeriesR44
