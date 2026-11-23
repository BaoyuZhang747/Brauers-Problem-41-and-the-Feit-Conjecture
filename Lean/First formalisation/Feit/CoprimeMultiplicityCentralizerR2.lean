import Feit.CoprimeMultiplicityNormalizationR2
import Feit.VirtualMultiplicityScalar
import Feit.CentralizerScalar

/-!+# The full centralizer comparison for coprime multiplicity

Determinant one on the genuine Hom space forces equal scalars whenever both
input representations act by scalars: their ratio has order dividing both
the actual Hom dimension and the actual quotient order. Specializing to
the full centralizer of the upper normal subgroup gives exactly the common
scalar required in `fin:coprime-multiplicity`, with the upper `R` unchanged.
The all-Galois return and matched-pair assembly remain separate obligations.
-/

noncomputable section
namespace Feit.CoprimeMultiplicityCentralizerR2
open VirtualMultiplicity CoprimeMultiplicityNormalizationR2

section ScalarRatio
variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (N : Subgroup G) [N.Normal]
  (Y : Representation K G V) (R : Representation K G W)

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- The scalar on the actual Hom action is the target scalar divided by
the source scalar, with the source inverse derived from its representation. -/
theorem representation_two_scalars (g : G) (a b : Kˣ)
    (hR : R g = (a : K) • (1 : Module.End K W))
    (hY : Y g = (b : K) • (1 : Module.End K V)) :
    representation N Y R (QuotientGroup.mk' N g) =
      ((a / b : Kˣ) : K) • (1 : Module.End K (Space N Y R)) := by
  apply LinearMap.ext
  intro f
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change representation N Y R (QuotientGroup.mk' N g) f v =
    ((a / b : Kˣ) : K) • f v
  rw [representation_mk, scalar_inverse Y g b hY, hR]
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul,
    div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, smul_smul, mul_comm]

/-- Coprime positive actual Hom dimension and determinant one identify the
two literal scalar values. No centralizer comparison is assumed. -/
theorem scalars_eq_of_normalized_multiplicity (g : G) (a b : Kˣ)
    (hR : R g = (a : K) • (1 : Module.End K W))
    (hY : Y g = (b : K) • (1 : Module.End K V))
    (hpos : 0 < Module.finrank K (Space N Y R))
    (hm : (Module.finrank K (Space N Y R)).Coprime (Nat.card (G ⧸ N)))
    (hdet : determinantLine (representation N Y R) = 1) : a = b := by
  let c : Kˣ := a / b
  have hs : representation N Y R (QuotientGroup.mk' N g) =
      (c : K) • (1 : Module.End K (Space N Y R)) :=
    representation_two_scalars N Y R g a b hR hY
  have hd : c ^ Module.finrank K (Space N Y R) = 1 := by
    apply Units.ext
    have he := congrArg Units.val (DFunLike.congr_fun hdet (QuotientGroup.mk' N g))
    change LinearMap.det (representation N Y R (QuotientGroup.mk' N g)) = 1 at he
    rw [hs, LinearMap.det_smul] at he
    simpa only [map_one, mul_one, Units.val_pow_eq_pow_val, Units.val_one] using he
  have hn : c ^ Nat.card (G ⧸ N) = 1 := by
    have ht : representation N Y R (QuotientGroup.mk' N g) ^ Nat.card (G ⧸ N) = 1 := by
      rw [← map_pow, pow_card_eq_one', map_one]
    rw [hs, smul_pow, one_pow] at ht
    obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K)).mp hpos
    apply Units.ext
    apply smul_left_injective K hf
    have he := congrArg (fun T : Module.End K (Space N Y R) => T f) ht
    simpa only [LinearMap.smul_apply, Module.End.one_apply,
      Units.val_pow_eq_pow_val, Units.val_one, one_smul] using he
  exact div_eq_one.mp ((pow_eq_one_iff_of_coprime hm).mp ⟨hd, hn⟩)

end ScalarRatio

section FullCentralizer
variable {A V W : Type*} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (N H : Subgroup A) [N.Normal]
  (R : Representation ℂ A V) (Y : Representation ℂ H W)
  [Representation.IsIrreducible (R.comp N.subtype)]
  [Representation.IsIrreducible (Y.comp (N.subgroupOf H).subtype)]

omit [Finite A] in
/-- Every element of the full upper centralizer acts on the lower extension
by the already specified upper scalar character. -/
theorem lower_eq_upper_centralizer_scalar
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (hpos : 0 < Module.finrank ℂ (Space (N.subgroupOf H) Y (R.comp H.subtype)))
    (hm : (Module.finrank ℂ (Space (N.subgroupOf H) Y (R.comp H.subtype))).Coprime
      (Nat.card (H ⧸ N.subgroupOf H)))
    (hdet : determinantLine (representation (N.subgroupOf H) Y (R.comp H.subtype)) = 1)
    (c : Subgroup.centralizer (N : Set A)) :
    Y ⟨(c : A), hC c.property⟩ =
      (CentralizerScalar.character N R c : ℂ) • (1 : Module.End ℂ W) := by
  let cH : Subgroup.centralizer ((N.subgroupOf H) : Set H) :=
    ⟨⟨(c : A), hC c.property⟩, fun x hx => Subtype.ext (c.property (x : A) hx)⟩
  have he := scalars_eq_of_normalized_multiplicity (N.subgroupOf H) Y (R.comp H.subtype)
    (cH : H) (CentralizerScalar.character N R c)
    (CentralizerScalar.character (N.subgroupOf H) Y cH)
    (CentralizerScalar.representation_eq_scalar N R c)
    (CentralizerScalar.representation_eq_scalar (N.subgroupOf H) Y cH)
    hpos hm hdet
  change Y (cH : H) = _
  rw [CentralizerScalar.representation_eq_scalar, ← he]

/-- The literal invariant ordinary constituent constructs the lower extension
and proves its common full-centralizer scalar with the same prescribed `R`.
Only the later all-Galois-return and matched-pair conclusions are omitted. -/
theorem exists_normalized_extension_with_full_centralizer
    (ψ : OrdinaryIrreducibleCharacter (N.subgroupOf H))
    (p m : ℕ) (hp : p.Prime) (hm : m.Coprime p)
    (hQ : IsPGroup p (H ⧸ N.subgroupOf H))
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (hinv : ∀ g : H, ∀ x : N.subgroupOf H,
      ψ.character (conjugationAction (N.subgroupOf H) g x) = ψ.character x)
    (hmult : characterInnerProduct ψ.character
      (Representation.character ((R.comp H.subtype).comp (N.subgroupOf H).subtype)) = (m : ℂ)) :
    ∃ Z : Representation ℂ H (Fin ψ.dimension → ℂ),
      Z.comp (N.subgroupOf H).subtype = ψ.representation ∧ Representation.IsIrreducible Z ∧
      Module.finrank ℂ (Space (N.subgroupOf H) Z (R.comp H.subtype)) = m ∧
      determinantLine (representation (N.subgroupOf H) Z (R.comp H.subtype)) = 1 ∧
      ∀ c : Subgroup.centralizer (N : Set A),
        Z ⟨(c : A), hC c.property⟩ =
          (CentralizerScalar.character N R c : ℂ) • (1 : Module.End ℂ (Fin ψ.dimension → ℂ)) := by
  obtain ⟨Z, hZ, hi, hd, hdet⟩ := exists_ordinary_normalized_extension
    (N.subgroupOf H) ψ (R.comp H.subtype) p m hQ hm hinv hmult
  let : Representation.IsIrreducible (Z.comp (N.subgroupOf H).subtype) := hZ ▸ ψ.irreducible
  have hpos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hp.ne_one (by
    simpa only [h0, Nat.coprime_zero_left] using hm))
  obtain ⟨k, hk⟩ := hQ.exists_card_dvd_pow
  have hcop : m.Coprime (Nat.card (H ⧸ N.subgroupOf H)) := (hm.pow_right k).of_dvd_right hk
  refine ⟨Z, hZ, hi, hd, hdet, ?_⟩
  exact lower_eq_upper_centralizer_scalar N H R Z hC (by rwa [hd]) (by rwa [hd]) hdet

end FullCentralizer
end Feit.CoprimeMultiplicityCentralizerR2
