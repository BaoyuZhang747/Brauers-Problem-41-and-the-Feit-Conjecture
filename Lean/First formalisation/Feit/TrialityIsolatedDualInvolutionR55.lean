import Feit.TrialityIsolatedBorelConstructionR55

/-! The original isolated-series torus character is the image of the SAME
dual involution. Its nontriviality and quadratic law are derived from the
actual injective torus-duality homomorphism, not supplied independently.
The actual duality map, involution and B/T/U geometry remain explicit
original-model data. This does not construct or classify all such models. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityIsolatedDualInvolutionR55
open TrialityIsolatedBorelConstructionR55 SubgroupActionRestrictionR8

theorem original_nontrivial {T Td : Type*} [Group T] [Group Td]
    (delta : Td →* (T →* ℂˣ)) (hinj : Function.Injective delta)
    (s : Td) (hs : s ≠ 1) : delta s ≠ 1 := by
  intro he
  apply hs
  apply hinj
  simpa only [map_one] using he

theorem original_quadratic {T Td : Type*} [Group T] [Group Td]
    (delta : Td →* (T →* ℂˣ)) (s : Td) (hs : s ^ 2 = 1)
    (t : T) : delta s t ^ 2 = 1 := by
  have h := congrArg (fun z : Td => delta z t) hs
  simpa only [map_pow, map_one, MonoidHom.pow_apply, MonoidHom.one_apply] using h

/-- Populate the existing Borel geometry with the canonical dual character.
Every subgroup and map is the same as in the original TU decomposition. -/
def original_geometry {S : Type} [Group S] (phi : MulAut S) (p : ℕ)
    (B T U : Subgroup S) (hTB : T ≤ B) (hUB : U ≤ B)
    (hdis : T ⊓ U = ⊥)
    (hfactor : ∀ b : B, ∃ t : T, ∃ u : U, (b : S) = t * u)
    [(U.subgroupOf B).Normal]
    (hB : phi ∈ preserves (MonoidHom.id (MulAut S)) B)
    (hT : phi ∈ preserves (MonoidHom.id (MulAut S)) T)
    (hU : ∀ u ∈ U, phi u ∈ U)
    (hpower : ∀ t : T, phi (t : S) = (t : S) ^ p)
    {Ddual : Type} [Group Ddual] (Td : Subgroup Ddual)
    (delta : Td →* (T →* ℂˣ)) (hinj : Function.Injective delta)
    (s : Ddual) (hsT : s ∈ Td) (hs : s ≠ 1)
    (hsquare : s ^ 2 = 1) : Geometry phi p where
  B := B
  T := T
  U := U
  torus_le := hTB
  radical_le := hUB
  disjoint := hdis
  factor := hfactor
  radical_normal := inferInstance
  borel_stable := hB
  torus_stable := hT
  radical_stable := hU
  torus_power := hpower
  eta := delta ⟨s, hsT⟩
  eta_nontrivial := original_nontrivial delta hinj ⟨s, hsT⟩
    (by intro h; exact hs (congrArg Subtype.val h))
  eta_quadratic := original_quadratic delta ⟨s, hsT⟩
    (by apply Subtype.ext; exact hsquare)

open TrialityIsolatedOriginalSeriesBindingR44 CyclicAutomorphismAmbient
open LangFixedTransporterR3 G2IsolatedRationalInversionR30

variable {S Ddual : Type} [Group S] [Group Ddual]
  (phi : MulAut S) (p : ℕ) (B T U : Subgroup S)
  (hTB : T ≤ B) (hUB : U ≤ B) (hdis : T ⊓ U = ⊥)
  (hfactor : ∀ b : B, ∃ t : T, ∃ u : U, (b : S) = t * u)
  [(U.subgroupOf B).Normal]
  (hB : phi ∈ preserves (MonoidHom.id (MulAut S)) B)
  (hT : phi ∈ preserves (MonoidHom.id (MulAut S)) T)
  (hU : ∀ u ∈ U, phi u ∈ U)
  (hpower : ∀ t : T, phi (t : S) = (t : S) ^ p)
  (Td : Subgroup Ddual) (delta : Td →* (T →* ℂˣ))
  (hinj : Function.Injective delta) (Fdual : MulAut Ddual)
  (s : fixedSubgroup Fdual) (hsT : (s : Ddual) ∈ Td)
  (hs : (s : Ddual) ≠ 1) (hsquare : (s : Ddual) ^ 2 = 1)

local notation "Doriginal" => original_geometry phi p B T U hTB hUB hdis
  hfactor hB hT hU hpower Td delta hinj (s : Ddual) hsT hs hsquare

/-- The published four-label dictionary is attached to the Borel built from
this very dual involution s. The original character remains unchanged under
the retained rational representative transport. -/
theorem original_isolated_matched [Fintype S]
    (f : ℕ) (hprime : Nat.Prime p) (hf : 0 < f) (hodd : Odd (p ^ f))
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
    (t : fixedSubgroup Fdual) (series : fixedSubgroup Fdual → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (source : SeriesSource phi p (p ^ f) (borelData phi p Doriginal) Fdual s series)
    (g : Ddual) (hg : g * (s : Ddual) * g⁻¹ = (t : Ddual))
    (hLang : Function.Surjective (lang (centralizerFrobenius Fdual s)))
    (hS : BrauerRealisationInput S) (hA : BrauerRealisationInput (Ambient phi))
    (hH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi))
    (chi : Irr S) (hchi : chi ∈ series t) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field = ⊥ := by
  exact TrialityIsolatedBorelConstructionR55.isolated_matched phi p f hprime hf hodd
    recognition Doriginal Fdual s t series hseries source g hg hLang hS hA hH chi hchi

end Feit.TrialityIsolatedDualInvolutionR55
