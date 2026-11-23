import Feit.E7DiagonalConjugateTorusR44
import Feit.E7DiagonalSameLangR43

/-! Original diagonal lower carrier, from the literal prime Levi and the
same E6 Lang witness. The order-eight/three/p matrices, prescribed line,
exact lower field, inclusion in S, torus intersection, corrected field
action and phase power are derived and fed to the retained same-witness
carrier theorem. The structural E6/torus maps, finite torus gate, positive
Frobenius action, Lang surjectivity and E6(q) perfectness remain precise
published inputs. No lower subgroup/line/RawCarrier conclusion is assumed. -/

noncomputable section
namespace Feit.E7DiagonalOriginalLowerR44
open E7DiagonalPrimeLeviR44 E7DiagonalOriginalTorusActionR44
  EndomorphismFixedPeriodR11 PrimeFieldMatrixCarrier

local instance (p : ℕ) : NeZero (torusOrder p) := ⟨ne_of_gt (torusOrder_pos p)⟩

variable {F E X : Type} [Field F] [Field E] [Algebra F E] [Group X]
  [Finite F] [Finite E] (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
  (hF : Nat.card F = p) (hE : Nat.card E = p ^ 2)
  (sigma : X →* X) (r : ℕ) (hr : 0 < r) [Finite (fixed sigma r)]
  (C : Subgroup X) (iota : Levi F →* C) (hiota : Function.Injective iota)
  (hprime : ∀ x : Levi F, sigma (iota x : X) = iota x)
  (hstable : ∀ c : C, sigma (c : X) ∈ C)
  (T0 : Subgroup X) [IsMulCommutative T0] (hT : T0 ≤ fixed sigma r)
  (hcentral : ∀ c : C, ∀ t : T0, Commute (c : X) (t : X))
  (theta : MulAut T0) (htheta : ∀ t : T0, (theta t : X) = sigma (t : X))
  (hgate : commutator (fixed sigma r) ⊔ (Subgroup.inclusion hT).range = ⊤)
  [Group.IsPerfect ↥(C ⊓ fixed sigma r : Subgroup X)]
  (hLang : ∀ n : C, ∃ b : C, (b : X)⁻¹ * sigma^[r] (b : X) = (n : X)⁻¹)
  (horder : orderOf (automorphism sigma r hr) = r)
  (a m j : ℕ) (hrange : r = 2 ^ a * m)

local notation "I" => LangCarrierGeometryR11.Ambient sigma r hr
local notation "D" => LangCarrierGeometryR11.normal sigma r hr
local notation "S" => E7DiagonalE6DerivedR44.derived sigma r hr
local notation "phi" => SemidirectProduct.inr
  (CyclicAutomorphismAmbient.generatorAut (automorphism sigma r hr))

include hp hodd hF hE hiota hprime hstable hcentral htheta hgate hLang horder hrange in
theorem exists_original_raw (hnonabelian : ¬ IsMulCommutative S) :
    Nonempty (E7DiagonalSamePairR43.RawCarrier S D phi
      (cyclotomicField (torusOrder p * p))
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (torusOrder p * 2 ^ a)) ^ j)) := by
  let basis := FiniteFieldMatrixCarrier.quadraticBasis p hp hF hE
  let i : Levi F →* X := C.subtype.comp iota
  have hi : Function.Injective i := Subtype.val_injective.comp hiota
  obtain ⟨d, hd, kappa, hkappa, hc, _hcOrder⟩ :=
    exists_original_line i hi p hp hodd hF hE
  let L0 := E7DiagonalPrimeLeviR44.lower i basis d
  letI : IsMulCommutative L0 :=
    Subgroup.range_isMulCommutative (E7DiagonalPrimeLeviR44.embedding i basis d)
  let c0 : L0 := E7DiagonalPrimeLeviR44.lowerEquiv i hi basis d (phase basis d p)
  have hL0 : ∀ l : L0, sigma l.val = l.val :=
    lower_fixed i basis d sigma hprime
  have hLC : L0 ≤ C := E7DiagonalE6DerivedR44.lower_le_E6 C iota basis d
  let n : C := ⟨((c0 ^ (m * j) : L0) : X), hLC (c0 ^ (m * j)).property⟩
  obtain ⟨b, hbLang⟩ := hLang n
  let T := torus sigma r hr T0 hT
  letI : IsMulCommutative T :=
    Subgroup.range_isMulCommutative (torusMap sigma r hr T0 hT)
  have hSD : S ≤ D := by
    rintro _ ⟨x, _hx, rfl⟩
    change (SemidirectProduct.inl x : I).right = 1
    rfl
  have hLS : LangCarrierGeometryR11.lower sigma r hr L0 hL0
      (c0 ^ (m * j)) (b : X) hbLang ≤ S :=
    E7DiagonalE6DerivedR44.conjugate_lower_le_derived sigma r hr C L0 hLC hL0
      (c0 ^ (m * j)) (b : X) b.property hbLang
  have hST : S ⊔ T = D :=
    E7DiagonalConjugateTorusR44.original_gate sigma r hr T0 hT hgate
  have hcomm := conjugate_lower_commutes sigma r hr T0 hT C hcentral
    L0 hL0 (c0 ^ (m * j)) (b : X) b.property hbLang hLC
  have hbase : Disjoint L0 T0 :=
    E7DiagonalTorusSeparationR44.original_lower_disjoint i hi basis d hd p hodd T0
      (fun t y => (hcentral (iota y) t).symm)
  have hdLT := E7DiagonalConjugateTorusR44.conjugate_disjoint sigma r hr C L0 T0 hT
    hcentral hL0 hbase (c0 ^ (m * j)) (b : X) b.property hbLang
  have hfield := corrected_field_action sigma r hr T0 hT C hstable hcentral
    L0 hL0 (c0 ^ (m * j)) (b : X) b.property hbLang theta htheta
  exact E7DiagonalSameLangR43.exists_raw_from_same_lang sigma r hr L0 hL0 c0 m j
    (b : X) hbLang S T hSD hLS (torus_le_normal sigma r hr T0 hT) hST
    hnonabelian hcomm hdLT kappa (cyclotomicField (torusOrder p * p)) hkappa
    (fieldAction sigma r hr T0 hT theta) hfield horder a (torusOrder p) hrange hc

end Feit.E7DiagonalOriginalLowerR44
