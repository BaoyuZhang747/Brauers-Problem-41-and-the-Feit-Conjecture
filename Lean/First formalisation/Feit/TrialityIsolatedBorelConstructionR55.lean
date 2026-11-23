import Feit.TrialityIsolatedOriginalSeriesBindingR44
import Feit.ParabolicLeviProjectionR13
import Feit.SubgroupActionRestrictionR8

/-! Populate the isolated triality Borel constructor from the original
Frobenius-stable decomposition B=TU. The projection, its surjectivity,
the full cyclic outer action and its quotient covariance are constructed,
not supplied. The actual B,T,U, torus-dual quadratic character and published
four-label induction dictionary remain primitive model inputs. No split-BN
model is imposed on the twisted group and no family outcome is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityIsolatedBorelConstructionR55
open CyclicAutomorphismAmbient SubgroupActionRestrictionR8
open ParabolicLeviProjectionR13 TrialityOriginalIsolatedR32
open TrialityIsolatedOriginalSeriesBindingR44 LangFixedTransporterR3
open G2IsolatedRationalInversionR30

variable {S : Type} [Group S] (phi : MulAut S) (p : ℕ)

structure Geometry where
  B : Subgroup S
  T : Subgroup S
  U : Subgroup S
  torus_le : T ≤ B
  radical_le : U ≤ B
  disjoint : T ⊓ U = ⊥
  factor : ∀ b : B, ∃ t : T, ∃ u : U, (b : S) = t * u
  radical_normal : (U.subgroupOf B).Normal
  borel_stable : phi ∈ preserves (MonoidHom.id (MulAut S)) B
  torus_stable : phi ∈ preserves (MonoidHom.id (MulAut S)) T
  radical_stable : ∀ u ∈ U, phi u ∈ U
  torus_power : ∀ t : T, phi (t : S) = (t : S) ^ p
  eta : T →* ℂˣ
  eta_nontrivial : eta ≠ 1
  eta_quadratic : ∀ t, eta t ^ 2 = 1

/-- The projection and entire cyclic outer action are the canonical ones
on the SAME original subgroups. Covariance follows from uniqueness of TU. -/
def borelData (D : Geometry phi p) : BorelData phi p := by
  letI : (D.U.subgroupOf D.B).Normal := D.radical_normal
  let A : Subgroup.zpowers phi →* MulAut D.B :=
    lowerHom (MonoidHom.id (MulAut S)) D.B (Subgroup.zpowers phi)
      (Subgroup.zpowers_le.mpr D.borel_stable)
  let tau : MulAut D.T :=
    lowerHom (MonoidHom.id (MulAut S)) D.T (Subgroup.zpowers phi)
      (Subgroup.zpowers_le.mpr D.torus_stable) (generatorAut phi)
  refine {
    B := D.B
    T := D.T
    quotient := projection D.B D.T D.U D.torus_le D.radical_le D.disjoint D.factor
    quotient_surjective := ?_
    outerAction := A
    covariance := fun _ _ => rfl
    tau := tau
    quotient_generator := ?_
    frobenius := ?_
    eta := D.eta
    nontrivial := D.eta_nontrivial
    quadratic := D.eta_quadratic }
  · intro t
    exact ⟨Subgroup.inclusion D.torus_le t,
      projection_levi D.B D.T D.U D.torus_le D.radical_le D.disjoint D.factor t⟩
  · intro b
    obtain ⟨t, u, hb⟩ := D.factor b
    let u' : D.U := ⟨phi u, D.radical_stable u u.property⟩
    have he : (A (generatorAut phi) b : S) = (tau t : S) * u' := by
      change phi (b : S) = phi (t : S) * phi (u : S)
      rw [hb, map_mul]
    rw [projection_of_factor D.B D.T D.U D.torus_le D.radical_le D.disjoint D.factor
      (A (generatorAut phi) b) (tau t) u' he,
      projection_of_factor D.B D.T D.U D.torus_le D.radical_le D.disjoint D.factor
        b t u hb]
  · intro t
    apply Subtype.ext
    exact D.torus_power t

/-- Apply the retained rational-series proof after constructing its Borel
input; neither an extension nor a matched-pair result is an input. -/
theorem isolated_matched [Fintype S] {Ddual : Type} [Group Ddual]
    (f : ℕ) (hprime : Nat.Prime p) (hf : 0 < f) (hodd : Odd (p ^ f))
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
    (D : Geometry phi p) (Fdual : MulAut Ddual) (s t : fixedSubgroup Fdual)
    (series : fixedSubgroup Fdual → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (source : SeriesSource phi p (p ^ f) (borelData phi p D) Fdual s series)
    (g : Ddual) (hg : g * (s : Ddual) * g⁻¹ = (t : Ddual))
    (hLang : Function.Surjective (lang (centralizerFrobenius Fdual s)))
    (hS : BrauerRealisationInput S) (hA : BrauerRealisationInput (Ambient phi))
    (hH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi))
    (chi : Irr S) (hchi : chi ∈ series t) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field = ⊥ := by
  obtain ⟨i, hi, hdegree, htrace, hirr, Q, hQ⟩ :=
    original_isolated_rational_extension_and_relation phi p f hprime hf hodd
      recognition (borelData phi p D) Fdual s t series hseries source g hg hLang
      hS hA hH chi hchi
  exact ⟨Q, hQ⟩

end Feit.TrialityIsolatedBorelConstructionR55
