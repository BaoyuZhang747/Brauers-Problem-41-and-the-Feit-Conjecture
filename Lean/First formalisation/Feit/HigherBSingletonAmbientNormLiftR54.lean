import Feit.HigherBSingletonEvenFieldNormR54
import Feit.HigherBSingletonShortRootR54
import Feit.InnerCorrectionPowerR12

/-! The same singleton SL3 torus and short-root block inside the original
ambient group. Literal coefficient Frobenius derives its swapped action,
prime-point fixation and third-torus normalization. The already derived
finite-field norm then produces the actual corrected lift. No ambient norm,
centralization, chosen lift or character/source result is assumed. The
original disjoint-support map and coefficient field action remain structural
interpretation data; the lower extension and full actor are separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonAmbientNormLiftR54
open Matrix FiniteFrobeniusFixedFieldR6 FiniteFieldFixedMatricesR3
open HigherBSingletonShortRootR54
open scoped MatrixGroups

variable (F L k : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Field k] [Finite k] [Algebra k L] [Algebra.IsAlgebraic k L]
  (m : ℕ) (hcard : Nat.card k = Nat.card F ^ (2 * m))
  {A : Type} [Group A]
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A)

def block : GL (Fin 3) k →* A where
  toFun g := iota (g, 1)
  map_one' := iota.map_one
  map_mul' g h := by
    simpa only [Prod.mul_def, mul_one] using iota.map_mul (g, 1) (h, 1)

def ambientTorus : kˣ × kˣ →* A :=
  (block k iota).comp (SpecialLinearGroup.toGL.comp
    (HigherBSingletonEvenFieldNormR54.torusSL F L k m hcard))

def primeTorus : (field F L 2)ˣ →* A :=
  (block k iota).comp (SpecialLinearGroup.toGL.comp
    ((SpecialLinearGroup.map
      (HigherBSingletonFiniteSpecialTorusR54.primeMap F L k
        (HigherBSingletonEvenFieldNormR54.quadraticEmbedding F L k m hcard))).comp
      (E7DiagonalPrimeLeviR44.normCorrected (basis F L 2 (by decide)))))

def rootOne : A :=
  iota (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd (1 : k)))

def thirdTorus : kˣ →* A := (block k iota).comp OddOrthogonalThirdTorusR34.third

theorem ambient_base (d : (field F L 2)ˣ) :
    ambientTorus F L k m hcard iota
      (HigherBSingletonFiniteSpecialTorusR54.basePair F L k
        (HigherBSingletonEvenFieldNormR54.quadraticEmbedding F L k m hcard) d) =
      primeTorus F L k m hcard iota d := by
  apply congrArg (fun M : SL(3, k) => block k iota (SpecialLinearGroup.toGL M))
  exact HigherBSingletonFiniteSpecialTorusR54.basePair_original F L k
    (HigherBSingletonEvenFieldNormR54.quadraticEmbedding F L k m hcard)
    (HigherBSingletonEvenFieldNormR54.quadraticEmbedding_apply F L k m hcard) d

theorem ambient_commutes_prime (z : kˣ × kˣ) (d : (field F L 2)ˣ) :
    Commute (ambientTorus F L k m hcard iota z) (primeTorus F L k m hcard iota d) := by
  rw [← ambient_base F L k m hcard iota]
  exact (Commute.all z _).map (ambientTorus F L k m hcard iota)

theorem ambient_commutes_root (z : kˣ × kˣ) :
    Commute (ambientTorus F L k m hcard iota z) (rootOne k iota) := by
  have h : Commute
      (SpecialLinearGroup.toGL (HigherBSingletonEvenFieldNormR54.torusSL F L k m hcard z),
        (1 : (shortHom (F := k)).range))
      ((1 : GL (Fin 3) k),
        (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd (1 : k))) := by
    show (_, _) * (_, _) = (_, _) * (_, _)
    simp only [Prod.mul_def, mul_one, one_mul]
  exact h.map iota

theorem ambient_commutes_third (z : kˣ × kˣ) (t : kˣ) :
    Commute (ambientTorus F L k m hcard iota z) (thirdTorus k iota t) :=
  (HigherBSingletonFiniteSpecialTorusR54.commutes_third F L k
    (HigherBSingletonEvenFieldNormR54.quadraticEmbedding F L k m hcard)
    (HigherBSingletonEvenFieldNormR54.quadraticEmbedding_apply F L k m hcard) z t).map
      (block k iota)

private theorem basePair_fixed (d : (field F L 2)ˣ) :
    SwappedFiniteFieldNorm.action (Nat.card F)
      (HigherBSingletonFiniteSpecialTorusR54.basePair F L k
        (HigherBSingletonEvenFieldNormR54.quadraticEmbedding F L k m hcard) d) =
      HigherBSingletonFiniteSpecialTorusR54.basePair F L k
        (HigherBSingletonEvenFieldNormR54.quadraticEmbedding F L k m hcard) d := by
  have hd : d ^ (Nat.card F ^ 2) = d := by
    apply Units.ext
    apply Subtype.ext
    exact (mem_field_iff F L 2 (d : field F L 2)).mp (d : field F L 2).property
  apply Prod.ext
  · change ((Units.map (HigherBSingletonEvenFieldNormR54.quadraticEmbedding F L k m hcard).toMonoidHom d)
      ^ Nat.card F) ^ Nat.card F = _
    rw [← pow_mul, ← pow_two, ← map_pow, hd]
    rfl
  · rfl

variable [Algebra F k] [Algebra.IsAlgebraic F k]
  (phi : A)
  (hfield : ∀ g : GL (Fin 3) k,
    phi * iota (g, 1) =
      iota (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom g, 1) * phi)

include hfield in
theorem field_torus (z : kˣ × kˣ) :
    phi * ambientTorus F L k m hcard iota z =
      ambientTorus F L k m hcard iota (SwappedFiniteFieldNorm.action (Nat.card F) z) * phi := by
  change phi * iota (SpecialLinearGroup.toGL
    (HigherBSingletonEvenFieldNormR54.torusSL F L k m hcard z), 1) = _
  rw [hfield]
  have hnatural (M : SL(3, k)) :
      GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom (SpecialLinearGroup.toGL M) =
        SpecialLinearGroup.toGL (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom M) := by
    apply Units.ext
    rfl
  rw [hnatural]
  have h := HigherBSingletonFiniteSpecialTorusR54.coefficient_frobenius F L k
    (HigherBSingletonEvenFieldNormR54.quadraticEmbedding F L k m hcard)
    (HigherBSingletonEvenFieldNormR54.quadraticEmbedding_apply F L k m hcard) z
  change SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom
    (HigherBSingletonEvenFieldNormR54.torusSL F L k m hcard z) = _ at h
  rw [h]
  rfl

include hfield in
theorem field_commutes_prime (d : (field F L 2)ˣ) :
    Commute phi (primeTorus F L k m hcard iota d) := by
  rw [← ambient_base F L k m hcard iota]
  show phi * _ = _ * phi
  rw [field_torus F L k m hcard iota phi hfield, basePair_fixed F L k m hcard]

include hfield in
theorem field_third (t : kˣ) :
    phi * thirdTorus k iota t = thirdTorus k iota (t ^ Nat.card F) * phi := by
  change phi * iota (OddOrthogonalThirdTorusR34.third t, 1) = _
  rw [hfield, OddOrthogonalThirdTorusR34.third_map]
  have hunit : Units.map (qFrobeniusEquiv F k).toMonoidHom t = t ^ Nat.card F := by
    apply Units.ext
    exact qFrobeniusEquiv_apply F k t
  rw [hunit]
  rfl

include hfield in
theorem exists_original_lift
    (hroot : ∀ t : k,
      phi * iota (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd t)) =
        iota (1, (shortHom (F := k)).rangeRestrict
          (Multiplicative.ofAdd (qFrobeniusEquiv F k t))) * phi)
    (hperiod : phi ^ (2 * m) = 1)
    (N : Subgroup A)
    (hSL : ∀ M : SL(3, k), iota (SpecialLinearGroup.toGL M, 1) ∈ N)
    (d : (field F L 2)ˣ) (a : ℕ) :
    ∃ x : kˣ,
      (ambientTorus F L k m hcard iota (x, 1) * phi) ^ (2 * m) =
        primeTorus F L k m hcard iota d ^ a ∧
      (ambientTorus F L k m hcard iota (x, 1) * phi) * phi⁻¹ ∈ N ∧
      Commute (ambientTorus F L k m hcard iota (x, 1) * phi)
        (primeTorus F L k m hcard iota d) ∧
      Commute (ambientTorus F L k m hcard iota (x, 1) * phi) (rootOne k iota) ∧
      ∀ t : kˣ, (ambientTorus F L k m hcard iota (x, 1) * phi) * thirdTorus k iota t =
        thirdTorus k iota (t ^ Nat.card F) * (ambientTorus F L k m hcard iota (x, 1) * phi) := by
  obtain ⟨x, hx⟩ := HigherBSingletonEvenFieldNormR54.exists_norm F L k m hcard (d ^ a)
  have hp : (ambientTorus F L k m hcard iota (x, 1) * phi) ^ (2 * m) =
      ambientTorus F L k m hcard iota
        (LangNormCarrier.twistedProduct (SwappedFiniteFieldNorm.action (Nat.card F))
          (x, 1) (2 * m)) * phi ^ (2 * m) := by
    refine InnerCorrectionPowerR12.corrected_power
      (SwappedFiniteFieldNorm.action (Nat.card F))
      (ambientTorus F L k m hcard iota) phi ?_ (x, 1) (2 * m)
    exact field_torus F L k m hcard iota phi hfield
  rw [hperiod, mul_one, hx, ambient_base F L k m hcard iota, map_pow] at hp
  have hu : Commute phi (rootOne k iota) := by
    have h := hroot 1
    change phi * iota (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd (1 : k))) =
      iota (1, (shortHom (F := k)).rangeRestrict (Multiplicative.ofAdd (1 : k))) * phi
    simpa only [map_one] using h
  refine ⟨x, hp, ?_, ?_, ?_, ?_⟩
  · rw [mul_inv_cancel_right]
    exact hSL (HigherBSingletonEvenFieldNormR54.torusSL F L k m hcard (x, 1))
  · show (_ * phi) * _ = _ * (_ * phi)
    rw [mul_assoc, (field_commutes_prime F L k m hcard iota phi hfield d).eq,
      ← mul_assoc, (ambient_commutes_prime F L k m hcard iota (x, 1) d).eq, mul_assoc]
  · show (_ * phi) * _ = _ * (_ * phi)
    rw [mul_assoc, hu.eq, ← mul_assoc,
      (ambient_commutes_root F L k m hcard iota (x, 1)).eq, mul_assoc]
  · intro t
    rw [mul_assoc, field_third F k iota phi hfield t, ← mul_assoc,
      (ambient_commutes_third F L k m hcard iota (x, 1) (t ^ Nat.card F)).eq, mul_assoc]

end Feit.HigherBSingletonAmbientNormLiftR54
