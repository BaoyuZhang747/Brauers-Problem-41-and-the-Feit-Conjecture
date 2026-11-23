import Feit.E7DiagonalNormalizedCarrierLineR38

/-! The corrected lower line in ANTI12.  Both original actors invert the
same torus character, so their product fixes it.  Its quotient period and
power compatibility are derived from the actual relations before applying
the retained normalized-carrier theorem.  No desired line is an input.
The actual E6 torus/actor dictionary and its lower-field computation remain
separate attachments. -/

noncomputable section
namespace Feit.E6TwistedAntiCorrectedLineR54
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]

/-- Multiplication by the original element of D leaves the quotient actor unchanged. -/
theorem corrected_period (D : Subgroup A) [D.Normal] (n phi : A) (hnD : n ∈ D) :
    period D (n * phi) = period D phi := by
  have hnq : QuotientGroup.mk' D n = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hnD
  simp only [period, map_mul, hnq, one_mul]

/-- The corrected actor retains the actual square of n, rather than assuming it trivial. -/
theorem corrected_power (n phi : A) (f : ℕ) (hc : Commute n phi)
    (hphi : phi ^ (2 * f) = 1) :
    (n * phi) ^ (2 * f) = (n ^ 2) ^ f := by
  rw [hc.mul_pow, hphi, mul_one, pow_mul]

/-- Two inversions of the SAME torus character give invariance under n*phi. -/
theorem corrected_invariant (T : Subgroup A) (n phi : A)
    (hn : n ∈ Subgroup.normalizer (T : Set A))
    (hphi : phi ∈ Subgroup.normalizer (T : Set A)) (beta : T →* ℂˣ)
    (hninv : ∀ t : T, ∀ ht : n * (t : A) * n⁻¹ ∈ T,
      beta ⟨n * (t : A) * n⁻¹, ht⟩ = (beta t)⁻¹)
    (hphiinv : ∀ t : T, ∀ ht : phi * (t : A) * phi⁻¹ ∈ T,
      beta ⟨phi * (t : A) * phi⁻¹, ht⟩ = (beta t)⁻¹) :
    ∀ t : T, ∀ ht : (n * phi) * (t : A) * (n * phi)⁻¹ ∈ T,
      beta ⟨(n * phi) * (t : A) * (n * phi)⁻¹, ht⟩ = beta t := by
  intro t ht
  have hpt : phi * (t : A) * phi⁻¹ ∈ T :=
    (Subgroup.mem_normalizer_iff.mp hphi (t : A)).mp t.property
  let u : T := ⟨phi * (t : A) * phi⁻¹, hpt⟩
  have hnu : n * (u : A) * n⁻¹ ∈ T :=
    (Subgroup.mem_normalizer_iff.mp hn (u : A)).mp u.property
  have hu : beta u = (beta t)⁻¹ := hphiinv t hpt
  calc
    beta ⟨(n * phi) * (t : A) * (n * phi)⁻¹, ht⟩ =
        beta ⟨n * (u : A) * n⁻¹, hnu⟩ := by
          apply congrArg beta
          apply Subtype.ext
          dsimp [u]
          group
    _ = (beta u)⁻¹ := hninv u hnu
    _ = beta t := by rw [hu, inv_inv]

/-- The same generated carrier supplements S once the actual D=S*T dictionary is attached. -/
theorem corrected_supplement (S D T : Subgroup A) [D.Normal] (n phi : A)
    (hnD : n ∈ D) (hD : D = S ⊔ T)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' D phi) = ⊤) :
    S ⊔ carrier T (n * phi) = ⊤ := by
  have hnq : QuotientGroup.mk' D n = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hnD
  have hg : Subgroup.zpowers (QuotientGroup.mk' D (n * phi)) = ⊤ := by
    simpa only [map_mul, hnq, one_mul] using hgen
  have hcover := ambient_cover D T (n * phi) hg
  rw [hD, sup_assoc, sup_eq_right.mpr (le_carrier T (n * phi))] at hcover
  exact hcover

/-- The actual ANTI12 lower line extends beta and takes the corrected actor to one. -/
theorem exists_corrected_line (D T : Subgroup A) [D.Normal] (n phi : A) (f : ℕ)
    (hTD : T ≤ D) (hnD : n ∈ D)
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
        Y (generator T (n * phi)) = 1 := by
  have hp0 : period D (n * phi) = 2 * f :=
    (corrected_period D n phi hnD).trans hperiod
  have hp1 : (n * phi) ^ period D (n * phi) = (n ^ 2) ^ f := by
    rw [hp0]
    exact corrected_power n phi f hc hphiorder
  have hp : (n * phi) ^ period D (n * phi) ∈ T := by
    rw [hp1]
    exact T.pow_mem hn2 f
  have hb : beta ⟨(n * phi) ^ period D (n * phi), hp⟩ = 1 := by
    have he : (⟨(n * phi) ^ period D (n * phi), hp⟩ : T) =
        (⟨n ^ 2, hn2⟩ : T) ^ f := Subtype.ext hp1
    rw [he, map_pow, hbeta, one_pow]
  exact E7DiagonalNormalizedCarrierLineR38.exists_line D T (n * phi) hTD
    ((Subgroup.normalizer (T : Set A)).mul_mem hn hphi) hp beta 1
    (corrected_invariant T n phi hn hphi beta hninv hphiinv)
    (by rw [one_pow, hb])

end Feit.E6TwistedAntiCorrectedLineR54
