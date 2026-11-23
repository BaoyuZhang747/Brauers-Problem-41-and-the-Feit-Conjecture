import Feit.E7DiagonalProductRawR43
import Feit.CyclotomicStandardRoots
import Feit.CyclicComplexPairingR3

/-! The same canonical phase selected from the upper character satisfies the
literal Lang power relation. The period membership and scalar compatibility
required by the product carrier are derived, with no lower-line power-value
conclusion supplied as input. -/

noncomputable section
open scoped IsMulCommutative
namespace Feit.E7DiagonalLangPhaseR43
open CyclicNormCarrier CanonicalCyclicExtension CyclicNormReturnExponent

theorem phase_power (a B m j : ℕ) [NeZero B] :
    (Units.map cyclotomicClosure.subtype.toMonoidHom
      (rootUnit a (primitiveRoot_isPrimitive (B * 2 ^ a)) ^ j)) ^ (2 ^ a * m) =
        CyclicComplexPairingR3.complexRoot B ^ (m * j) := by
  apply Units.ext
  exact congrArg (fun z : cyclotomicClosure => (z : ℂ))
    (primitiveRoot_mul_power_relation B (2 ^ a) m j)

variable {A : Type} [Group A] [Finite A]

theorem lang_power_mem (D L : Subgroup A) [D.Normal] (h : A)
    (a m j : ℕ) (hperiod : period D h = 2 ^ a * m)
    (c : L) (hpower : h ^ (2 ^ a * m) = (c : A) ^ (m * j)) :
    h ^ period D h ∈ L := by
  rw [hperiod, hpower]
  exact L.pow_mem c.property _

theorem lang_power_value (D L : Subgroup A) [D.Normal] (h : A)
    (a B m j : ℕ) [NeZero B] (hperiod : period D h = 2 ^ a * m)
    (c : L) (hpower : h ^ (2 ^ a * m) = (c : A) ^ (m * j))
    (kappa : L →* ℂˣ) (hc : kappa c = CyclicComplexPairingR3.complexRoot B) :
    (Units.map cyclotomicClosure.subtype.toMonoidHom
      (rootUnit a (primitiveRoot_isPrimitive (B * 2 ^ a)) ^ j)) ^ period D h =
        kappa ⟨h ^ period D h, lang_power_mem D L h a m j hperiod c hpower⟩ := by
  have he : (⟨h ^ period D h, lang_power_mem D L h a m j hperiod c hpower⟩ : L) =
      c ^ (m * j) := Subtype.ext (by simpa only [Subgroup.coe_pow, hperiod] using hpower)
  rw [he, kappa.map_pow, hc, hperiod]
  exact phase_power a B m j

theorem exists_raw_from_lang (S D L T : Subgroup A) [D.Normal]
    [IsMulCommutative L] [IsMulCommutative T]
    (hSD : S ≤ D) (hLS : L ≤ S) (hTD : T ≤ D) (hST : S ⊔ T = D)
    (hnonabelian : ¬ IsMulCommutative S)
    (hcommute : ∀ l : L, ∀ t : T, Commute (l : A) (t : A)) (hd : Disjoint L T)
    (kappa : L →* ℂˣ) (K : IntermediateField ℚ ℂ)
    (hkappa : characterField (fun l => (kappa l : ℂ)) = K)
    (phi h : A)
    (hgen : ∀ q : A ⧸ D, q ∈ Subgroup.zpowers (QuotientGroup.mk' D phi))
    (hcoset : QuotientGroup.mk' D h = QuotientGroup.mk' D phi)
    (hfix : ∀ l : L, h * (l : A) * h⁻¹ = l)
    (field : MulAut T) (hfield : ∀ t : T, (field t : A) = h * (t : A) * h⁻¹)
    (a B m j : ℕ) [NeZero B] (hperiod : period D h = 2 ^ a * m)
    (c : L) (hpower : h ^ (2 ^ a * m) = (c : A) ^ (m * j))
    (hc : kappa c = CyclicComplexPairingR3.complexRoot B) :
    Nonempty (E7DiagonalSamePairR43.RawCarrier S D phi K
      (rootUnit a (primitiveRoot_isPrimitive (B * 2 ^ a)) ^ j)) :=
  E7DiagonalProductRawR43.exists_raw S D L T hSD hLS hTD hST hnonabelian
    hcommute hd kappa K hkappa phi h hgen hcoset hfix field hfield
    (lang_power_mem D L h a m j hperiod c hpower) _
    (lang_power_value D L h a B m j hperiod c hpower kappa hc)

end Feit.E7DiagonalLangPhaseR43
