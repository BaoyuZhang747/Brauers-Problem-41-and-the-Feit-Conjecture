import Feit.HigherBSingletonAmbientNormLiftR54
import Feit.HigherBSingletonNormalizedLowerR54

/-! The original singleton lower extension on the SAME corrected ambient
lift. The actual even-field norm chooses x once; its power and quotient
coset derive the hypotheses of the normalized-line constructor. No selected
line, norm lift, invariance, or field outcome is supplied. Ambient embedding,
quotient order and original model interpretation remain structural inputs;
the upper character/common returns and full actor remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonOriginalLowerR55
open Matrix FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open HigherBSingletonShortRootR54 HigherBSingletonCoreLineR54
open HigherBSingletonPrimeTorusLineR54 HigherBSingletonNormalizedLowerR54
open HigherBSingletonAmbientNormLiftR54 CyclicComplexPairingR3
open scoped MatrixGroups

section Coordinates
variable {F E k A : Type} [Field F] [Field E] [Algebra F E]
  [Field k] [Finite k] [Group A]
  (f : F →+* k) (b : Module.Basis (Fin 2) F E)
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A) (d : Eˣ)

private theorem core_prime :
    coreMap f b iota d (E7DiagonalPrimeLeviR44.generator d, 1) =
      iota (SpecialLinearGroup.toGL (HigherBSingletonPrimeTorusLineR54.torusSL f b d), 1) := by
  change iota (SpecialLinearGroup.toGL
    (HigherBSingletonPrimeTorusLineR54.torusSL f b d) *
      OddOrthogonalThirdTorusR34.third 1,
    (shortHom (F := k)).rangeRestrict 1) = _
  rw [map_one, mul_one, map_one]

private theorem core_root :
    coreMap f b iota d
      (1, E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k))) =
      rootOne k iota := by
  change iota (SpecialLinearGroup.toGL
    (HigherBSingletonPrimeTorusLineR54.torusSL f b 1) *
      OddOrthogonalThirdTorusR34.third 1,
    (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd (1 : k))) = _
  rw [map_one, map_one, map_one, one_mul]
  rfl

private theorem torus_third (t : kˣ) :
    torusMap f b iota d t = thirdTorus k iota t := by
  change iota (SpecialLinearGroup.toGL
    (HigherBSingletonPrimeTorusLineR54.torusSL f b 1) *
      OddOrthogonalThirdTorusR34.third t,
    (shortHom (F := k)).rangeRestrict 1) = _
  rw [map_one, map_one, one_mul, map_one]
  rfl
end Coordinates

variable (F L k : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Field k] [Finite k] [Algebra k L] [Algebra.IsAlgebraic k L]
  (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m))

/-- The literal prime coefficient map already constructed with the norm. -/
abbrev coefficient : F →+* k :=
  HigherBSingletonFiniteSpecialTorusR54.primeMap F L k
    (HigherBSingletonEvenFieldNormR54.quadraticEmbedding F L k m hcard)

variable {A : Type} [Group A] [Finite A]
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A)

/-- This predicate names the exact output line and intersection, without
introducing any additional choice or input obligation. -/
def LowerOn (d : (field F L 2)ˣ) (p s j : ℕ) (D : Subgroup A) (h : A) : Prop :=
  let f := coefficient F L k m hcard
  let b := basis F L 2 (by decide)
  CyclicNormCarrier.carrier (base f b iota d) h ⊓ D = base f b iota d ∧
  ∃ betaM : (lowerMap f b iota d).range →* ℂˣ,
    characterField (fun x => (betaM x : ℂ)) = cyclotomicField (8 * p) ∧
    ∃ Y : CyclicNormCarrier.carrier (base f b iota d) h →* ℂˣ,
      (∀ x, Y (Subgroup.inclusion
        ((lower_le_base f b iota d).trans (CyclicNormCarrier.le_carrier _ _)) x) = betaM x) ∧
      Y (CyclicNormCarrier.generator (base f b iota d) h) = complexRoot (8 * s) ^ j ∧
      (∀ t, Y ⟨torusMap f b iota d t,
        CyclicNormCarrier.le_carrier _ _
          ((show (torusMap f b iota d).range ≤ base f b iota d from le_sup_right) ⟨t,rfl⟩)⟩ = 1)

variable [Algebra F k] [Algebra.IsAlgebraic F k]

/-- The same actual norm lift yields the lower extension with its original
CF(8p) restriction and prescribed root value. The quotient order is derived
from its unchanged field coset; no second ambient lift is chosen. -/
theorem exists_original_lower
    (hiota : Function.Injective iota)
    (d : (field F L 2)ˣ) (hd8 : orderOf d = 8)
    (p : ℕ) [CharP k p] (hp : p.Prime) (hodd : Odd p)
    (phi : A)
    (hfield : ∀ g : GL (Fin 3) k,
      phi * iota (g, 1) =
        iota (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom g, 1) * phi)
    (hroot : ∀ t : k,
      phi * iota (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd t)) =
        iota (1, (shortHom (F := k)).rangeRestrict
          (Multiplicative.ofAdd (qFrobeniusEquiv F k t))) * phi)
    (hphi : phi ^ (2 * m) = 1)
    (N D : Subgroup A) [D.Normal] (hND : N ≤ D)
    (hSL : ∀ M : SL(3, k), iota (SpecialLinearGroup.toGL M, 1) ∈ N)
    (hBD : base (coefficient F L k m hcard) (basis F L 2 (by decide)) iota d ≤ D)
    (hperiod : CyclicNormCarrier.period D phi = 2 * m)
    (s r j : ℕ) (hs : 0 < s) (hsr : 2 * m = s * r) :
    ∃ x : kˣ,
      let h := ambientTorus F L k m hcard iota (x, 1) * phi
      h * phi⁻¹ ∈ N ∧
      QuotientGroup.mk' D h = QuotientGroup.mk' D phi ∧
      h ^ (s * r) = primeTorus F L k m hcard iota d ^ (r * j) ∧
      LowerOn F L k m hcard iota d p s j D h := by
  obtain ⟨x, hx, hcoset, hd, hu, ht⟩ := exists_original_lift
    F L k m hcard iota phi hfield hroot hphi N hSL d (r * j)
  let h := ambientTorus F L k m hcard iota (x, 1) * phi
  have he : QuotientGroup.mk' D h = QuotientGroup.mk' D phi := by
    have hm : QuotientGroup.mk' D (h * phi⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hND hcoset)
    rw [map_mul, map_inv] at hm
    exact mul_inv_eq_one.mp hm
  have horder : CyclicNormCarrier.period D h = s * r := by
    change orderOf (QuotientGroup.mk' D h) = _
    rw [he]
    exact hperiod.trans hsr
  let f := coefficient F L k m hcard
  let b := basis F L 2 (by decide)
  have hdp : coreMap f b iota d (E7DiagonalPrimeLeviR44.generator d, 1) =
      primeTorus F L k m hcard iota d := by
    exact core_prime f b iota d
  have hdu : coreMap f b iota d
      (1, E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k))) =
      rootOne k iota := core_root f b iota d
  have hpower : h ^ (s * r) = primeTorus F L k m hcard iota d ^ (r * j) := by
    rw [← hsr]
    exact hx
  let sigma : MulAut kˣ := Units.mapEquiv (qFrobeniusEquiv F k).toMulEquiv
  have hsigma (t : kˣ) : sigma t = t ^ Nat.card F := by
    apply Units.ext
    exact qFrobeniusEquiv_apply F k t
  refine ⟨x, hcoset, he, hpower, ?_⟩
  apply original_normalized_lower f b iota d hiota hd8 p hp hodd D hBD h
    (by rw [hdp]; exact hd) (by rw [hdu]; exact hu) sigma
    (fun t => ?_) s r j hs horder (by rw [hdp]; exact hpower)
  rw [torus_third, torus_third, hsigma]
  exact ht t

end Feit.HigherBSingletonOriginalLowerR55
