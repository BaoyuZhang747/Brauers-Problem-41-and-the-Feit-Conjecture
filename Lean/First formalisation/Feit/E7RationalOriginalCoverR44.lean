import Feit.E7DiagonalOriginalPairR44
import Feit.E7RationalSeriesBasicSetR44

/-! The original odd-E7 rational-parent conclusion with its stable basic set
constructed from the same rational series. The radius is p at p=3 and 3p
otherwise, so the actual source primes are exactly outside 2,3,p.
The existing original prime-Levi/Lang construction and full-cover transport
are reused. No lower carrier, BlockBasisAt, extension or matched pair is an
input. Actual E7 structural and CE fixed-convention source dictionaries remain.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E7RationalOriginalCoverR44
open E7DiagonalPrimeLeviR44 EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier
  NumberField CyclicSemidirectDetectorGeometry SourceCyclicConductorR2
  E7RationalSeriesBasicSetR44

def conductorRadius (p : ℕ) : ℕ := if p = 3 then p else 3 * p

theorem conductorRadius_pos (p : ℕ) (hp : p.Prime) : 0 < conductorRadius p := by
  have hpos := hp.pos
  unfold conductorRadius
  split <;> positivity

theorem conductorRadius_number (p : ℕ) :
    8 * conductorRadius p = torusOrder p * p := by
  by_cases h : p = 3 <;> simp [conductorRadius, torusOrder, h] <;> omega

/-- The original detector primes satisfy the precise CE admissibility range. -/
theorem outside_radius (p ell : ℕ) (hell : ell.Prime)
    (h2 : ell ≠ 2) (hnr : ¬ ell ∣ conductorRadius p) : 5 ≤ ell ∧ ell ≠ p := by
  have h3 : ell ≠ 3 := by
    intro he
    apply hnr
    rw [he]
    unfold conductorRadius
    split_ifs with hp3
    · simpa only [hp3] using (dvd_refl 3)
    · exact dvd_mul_right 3 p
  have hne : ell ≠ p := by
    intro he
    apply hnr
    rw [he]
    unfold conductorRadius
    split_ifs
    · exact dvd_refl p
    · exact dvd_mul_left p 3
  exact ⟨TwoPrimeExtensionConductor.five_le_of_prime_ne hell h2 h3, hne⟩

local instance (p : ℕ) : NeZero (torusOrder p) := ⟨ne_of_gt (torusOrder_pos p)⟩

variable {F E X U : Type} [Field F] [Field E] [Algebra F E] [Group X]
  [Finite F] [Finite E] [Group U] [Finite U]
  (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
  (hF : Nat.card F = p) (hE : Nat.card E = p ^ 2)
  (sigma : X →* X) (r : ℕ) (hr : 0 < r) [Finite (fixed sigma r)]
  (C : Subgroup X) (iota : Levi F →* C) (hiota : Function.Injective iota)
  (hprime : ∀ x : Levi F, sigma (iota x : X) = iota x)
  (hstable : ∀ c : C, sigma (c : X) ∈ C)
  (T0 : Subgroup X) [IsMulCommutative T0] (hT : T0 ≤ fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (thetaT : MulAut T0) (htheta : ∀ t : T0, (thetaT t : X) = sigma (t : X))
  (hgate : commutator (fixed sigma r) ⊔ (Subgroup.inclusion hT).range = ⊤)
  [Group.IsPerfect ↥(C ⊓ fixed sigma r : Subgroup X)]
  (hLang : ∀ n : C, ∃ b : C, (b : X)⁻¹ * sigma^[r] (b : X) = (n : X)⁻¹)
  (horder : orderOf (automorphism sigma r hr) = r)
  (a m : ℕ) (hrange : r = 2 ^ a * m) (hm : Odd m)

local notation "A" => LangCarrierGeometryR11.Ambient sigma r hr
local notation "D" => LangCarrierGeometryR11.normal sigma r hr
local notation "S" => E7DiagonalE6DerivedR44.derived sigma r hr
local notation "phi" => SemidirectProduct.inr
  (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))

include hp hodd hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange hm in
theorem exists_original_cover_pair_from_series
    [hSNormal : (S).Normal]
    (hnonabelian : ¬ IsMulCommutative S)
    (hsplit : (D).IsComplement' (Subgroup.zpowers phi))
    (chi : Irr D) (rho : Irr S)
    (hrestrict : ∀ s : S, ∀ hs : s.val ∈ D, chi ⟨s.val, hs⟩ = rho s)
    (hrational : chi.field = ⊥)
    (hfield : ∀ d : D, chi (MulAut.conjNormal phi d) = chi d)
    {Label : Type} (series : Label → Set (Irr D))
    (hpartition : ∀ i j (psi : Irr D), psi ∈ series i → psi ∈ series j → i = j)
    (perm : A → Label → Label)
    (hperm : ∀ g t psi, psi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) psi ∈ series (perm g t))
    (s : Label) (hchi : chi ∈ series s)
    (Kchar : IntermediateField ℚ ℂ) [NumberField Kchar]
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hB : BrauerRealisationInput (overgroup D phi (2 ^ a)))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput D)
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), 5 ≤ ell → ell ≠ p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis D (residue ell hell) Kchar (series s))
    (hcentralizer : Subgroup.centralizer (S : Set A) = ⊥)
    (hfull : Function.Surjective (conjugationAction S))
    (cover : UniversalPerfectCentralCover U S) (hS : Subgroup.center S = ⊥)
    (thetaU : OrdinaryIrreducibleCharacter U)
    (hchar : ∀ u, thetaU.character u = rho (cover.projection u)) :
    ∃ Q : CyclotomicMatchedPairRealization U thetaU thetaU.automorphismStabilizer,
      Q.pair.alpha.field = cyclotomicField (torusOrder p * p) := by
  have hinv := E7RationalParentInvarianceR43.ambient_fixed D phi hsplit chi hfield
  have hpub : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 →
      ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
        (residue ell hell).NavarroStableTraceInput D := by
    intro ell hell h2 hnr
    exact hpublished ell hell (outside_radius p ell hell h2 hnr).1
      (outside_radius p ell hell h2 hnr).2
  have hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 →
      ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (BlockBasisAt D (complement phi m) chi ell (residue ell hell)) := by
    intro ell hell h2 hnr
    letI : Fact ell.Prime := ⟨hell⟩
    have hadm := outside_radius p ell hell h2 hnr
    exact ⟨blockBasisAt D series hpartition perm hperm s chi hchi
      (residue ell hell) Kchar (complement phi m) hinv
      (hpub ell hell h2 hnr).1 (hCE ell hell hadm.1 hadm.2)⟩
  exact E7DiagonalOriginalPairR44.exists_original_cover_pair p hp hodd hF hE
    sigma r hr C iota hiota hprime hstable T0 hT hcentral thetaT htheta hgate
    hLang horder a m hrange hm hnonabelian hsplit chi rho hrestrict hrational hfield
    (conductorRadius p) (conductorRadius_pos p hp) (conductorRadius_number p)
    hA hD hB residue hpub hsets hcentralizer hfull cover hS thetaU hchar

end Feit.E7RationalOriginalCoverR44
