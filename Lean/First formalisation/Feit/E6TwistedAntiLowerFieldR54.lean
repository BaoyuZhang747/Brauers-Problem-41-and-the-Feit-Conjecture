import Feit.E6TwistedAntiCorrectedLineR54
import Feit.NormalizerCyclicQuotientR14
import Feit.LinearCharacters

/-! Exact fields of the SAME ANTI12 line. Normalizer coordinates show that
giving the corrected generator value one adds no character values. The
literal intersection with the original normal subgroup retains exactly
the restricted torus values. The final constructor consumes the actual
ANTI12 relations, not a desired line or field conclusion. -/
noncomputable section
namespace Feit.E6TwistedAntiLowerFieldR54
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]

theorem carrier_line_range (T : Subgroup A) (g : A)
    (hnorm : g ∈ Subgroup.normalizer (T : Set A)) (beta : T →* ℂˣ)
    (Y : carrier T g →* ℂˣ)
    (hT : ∀ t : T, Y (Subgroup.inclusion (le_carrier T g) t) = beta t)
    (hg : Y (generator T g) = 1) :
    Set.range (fun x => (Y x : ℂ)) = Set.range (fun t => (beta t : ℂ)) := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, rfl⟩
    obtain ⟨t, k, ht⟩ := NormalizerCyclicQuotientR14.exists_zpow T g hnorm x
    have he : Subgroup.inclusion (le_carrier T g) t * generator T g ^ k = x :=
      Subtype.ext ht
    have hy : Y x = beta t := by
      rw [← he, map_mul, map_zpow, hg, one_zpow, mul_one, hT]
    exact ⟨t, congrArg (fun u : ℂˣ => (u : ℂ)) hy.symm⟩
  · rintro z ⟨t, rfl⟩
    exact ⟨Subgroup.inclusion (le_carrier T g) t,
      congrArg (fun u : ℂˣ => (u : ℂ)) (hT t)⟩

theorem carrier_line_field (T : Subgroup A) (g : A)
    (hnorm : g ∈ Subgroup.normalizer (T : Set A)) (beta : T →* ℂˣ)
    (Y : carrier T g →* ℂˣ)
    (hT : ∀ t : T, Y (Subgroup.inclusion (le_carrier T g) t) = beta t)
    (hg : Y (generator T g) = 1) :
    characterField (fun x => (Y x : ℂ)) = characterField (fun t => (beta t : ℂ)) := by
  unfold characterField
  rw [carrier_line_range T g hnorm beta Y hT hg]

theorem normal_restriction_field (D S T : Subgroup A) (g : A) (hSD : S ≤ D)
    (hinter : carrier T g ⊓ D = T) (beta : T →* ℂˣ)
    (Y : carrier T g →* ℂˣ)
    (hT : ∀ t : T, Y (Subgroup.inclusion (le_carrier T g) t) = beta t) :
    characterField (fun x : (S ⊓ carrier T g : Subgroup A) =>
      (Y (Subgroup.inclusion inf_le_right x) : ℂ)) =
    characterField (fun x : (T ⊓ S : Subgroup A) =>
      (beta (Subgroup.inclusion inf_le_left x) : ℂ)) := by
  apply le_antisymm <;> apply characterField_mono_range
  · rintro z ⟨x, rfl⟩
    have hxT : (x : A) ∈ T := hinter.le ⟨x.property.2, hSD x.property.1⟩
    let t : T := ⟨x, hxT⟩
    refine ⟨⟨x, hxT, x.property.1⟩, ?_⟩
    exact congrArg (fun u : ℂˣ => (u : ℂ)) (hT t).symm
  · rintro z ⟨x, rfl⟩
    let t : T := Subgroup.inclusion inf_le_left x
    refine ⟨⟨x, x.property.2, le_carrier T g x.property.1⟩, ?_⟩
    exact congrArg (fun u : ℂˣ => (u : ℂ)) (hT t)

theorem exists_corrected_line_fields (D S T : Subgroup A) [D.Normal]
    (hSD : S ≤ D) (n phi : A) (f : ℕ) (hTD : T ≤ D) (hnD : n ∈ D)
    (hn : n ∈ Subgroup.normalizer (T : Set A))
    (hphi : phi ∈ Subgroup.normalizer (T : Set A))
    (hperiod : period D phi = 2 * f) (hphiorder : phi ^ (2 * f) = 1)
    (hc : Commute n phi) (hn2 : n ^ 2 ∈ T) (beta : T →* ℂˣ)
    (hbeta : beta ⟨n ^ 2, hn2⟩ = 1)
    (hninv : ∀ t : T, ∀ ht : n * (t : A) * n⁻¹ ∈ T,
      beta ⟨n * (t : A) * n⁻¹, ht⟩ = (beta t)⁻¹)
    (hphiinv : ∀ t : T, ∀ ht : phi * (t : A) * phi⁻¹ ∈ T,
      beta ⟨phi * (t : A) * phi⁻¹, ht⟩ = (beta t)⁻¹) :
    carrier T (n * phi) ⊓ D = T ∧
    ∃ Y : carrier T (n * phi) →* ℂˣ,
      (∀ t : T, Y (Subgroup.inclusion (le_carrier T (n * phi)) t) = beta t) ∧
      Y (generator T (n * phi)) = 1 ∧
      characterField (fun x => (Y x : ℂ)) = characterField (fun t => (beta t : ℂ)) ∧
      characterField (fun x : (S ⊓ carrier T (n * phi) : Subgroup A) =>
        (Y (Subgroup.inclusion inf_le_right x) : ℂ)) =
      characterField (fun x : (T ⊓ S : Subgroup A) =>
        (beta (Subgroup.inclusion inf_le_left x) : ℂ)) := by
  obtain ⟨hi, Y, hY, hg⟩ := E6TwistedAntiCorrectedLineR54.exists_corrected_line
    D T n phi f hTD hnD hn hphi hperiod hphiorder hc hn2 beta hbeta hninv hphiinv
  exact ⟨hi, Y, hY, hg,
    carrier_line_field T (n * phi) ((Subgroup.normalizer (T : Set A)).mul_mem hn hphi)
      beta Y hY hg,
    normal_restriction_field D S T (n * phi) hSD hi beta Y hY⟩

end Feit.E6TwistedAntiLowerFieldR54
