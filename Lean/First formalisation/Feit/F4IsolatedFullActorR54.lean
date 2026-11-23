import Feit.F4IsolatedOriginalSourceBindingR44
import Feit.G2OriginalIsolatedOddR29
import Feit.TypeASourceTransportR43

/-! The original isolated-field producer, followed by the retained actual
actor restriction. The same ordinary field automorphism generates all outer
automorphisms only where its structural recognition is actually populated.
In the intended F4 application this is the odd-characteristic branch;
characteristic-two graph actors and exceptional covers are not supplied.
No matched pair, extension, source condition or character-inertia equality
is a field of the raw source inputs below. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4IsolatedFullActorR54
open CyclicAutomorphismAmbient LangFixedTransporterR3
open F4IsolatedOriginalSourceBindingR44

/-- Derive the original field-action pair, then restrict it to the actual
full stabilizer of that very character using the same normal identification. -/
theorem original_isolated_full_stabilizer
    {G Ddual : Type} [Group G] [Fintype G] [Nontrivial G] [Group Ddual]
    (phi : MulAut G) (p f : ℕ) (psi : MulAut Ddual)
    (hq : 2 ≤ p ^ f)
    (A : G2OriginalIsolatedOddR29.FieldRecognition phi f)
    (isolated : fixedSubgroup (psi ^ f) → Prop)
    (centralizerClass : fixedSubgroup (psi ^ f) → Option IsolatedClass)
    (series : fixedSubgroup (psi ^ f) → Set (Irr G))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (C : ParameterClassification p (fixedSubgroup (psi ^ f)) isolated centralizerClass)
    (B : OriginalSources phi p f psi isolated centralizerClass series)
    (t : fixedSubgroup (psi ^ f)) (ht : isolated t) (hne : t ≠ 1)
    (chi : Irr G) (hchi : chi ∈ series t)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    Nonempty (CyclotomicMatchedPairRealization G chi.realization
      chi.realization.automorphismStabilizer) := by
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi) := by
    rw [G2OriginalIsolatedOddR29.action_eq phi f A]
    exact A.equivalence.injective
  obtain ⟨P⟩ := original_isolated_field_relation phi p f psi hq A.order hfaith
    isolated centralizerClass series hseries C B t ht hne chi hchi hBrauer
  have hfull : (CyclicLiftSourceTransportR14.action phi).range = ⊤ := by
    rw [G2OriginalIsolatedOddR29.action_eq phi f A]
    exact MonoidHom.range_eq_top.mpr A.equivalence.surjective
  exact ⟨TypeASourceTransportR43.restrictAction P
    chi.realization.automorphismStabilizer (by rw [hfull]; exact le_top)
    (fun x => chi.realization.inner_le_automorphismStabilizer ⟨x, rfl⟩)⟩

end Feit.F4IsolatedFullActorR54
