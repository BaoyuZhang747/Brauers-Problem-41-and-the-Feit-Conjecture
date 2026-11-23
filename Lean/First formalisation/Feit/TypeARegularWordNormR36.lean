import Feit.StandardSpecialSchemeCoordinatesR8
import Feit.GroupSchemeNormTransportR12

/-! The exact native norm from the SAME rational Levi correction gives
the period of the original full regular word. The right coordinate is
the full graph/field coordinate; no scalar quotient is used. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TypeARegularWordNormR36
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 LangNormCarrier

private theorem regular_power_of_norm
    {N R Q X : Type*} [Group N] [Group R] [Group Q] [Group X]
    (A : Q →* MulAut R) (B : Q →* MulAut N) (j : N →* R)
    (i : N →* X) (hi : Function.Injective i) (F : X →* X) (q : Q)
    (hj : ∀ n, j (B q n) = A q (j n))
    (hF : ∀ n, i (B q n) = F (i n))
    (g : N) (r : ℕ) (hnorm : twistedProduct F (i g) r = 1)
    (hq : q ^ r = 1) : (⟨j g, q⟩ : R ⋊[A] Q) ^ r = 1 := by
  have hn : twistedProduct (B q).toMonoidHom g r = 1 := by
    apply hi
    rw [map_one, GroupSchemeNormTransportR12.twistedProduct_map
      (B q).toMonoidHom F i hF, hnorm]
  have hr : twistedProduct (A q).toMonoidHom (j g) r = 1 := by
    rw [← GroupSchemeNormTransportR12.twistedProduct_map
      (B q).toMonoidHom (A q).toMonoidHom j hj, hn, map_one]
  apply SemidirectProduct.ext
  · change ((⟨j g, q⟩ : R ⋊[A] Q) ^ r).left = 1
    have hp := semidirect_power_left (A q).toMonoidHom A
      (MonoidHom.id R) q (fun _ => rfl) (j g) r
    exact hp.trans hr
  · change SemidirectProduct.rightHom ((⟨j g, q⟩ : R ⋊[A] Q) ^ r) = 1
    rw [map_pow]
    exact hq

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n p f : ℕ)
  [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (hq : Nat.card F = p ^ f)
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq

theorem word_power_of_exact_norm (g : SpecialLinearGroup (Fin n) F)
    (b : Bool) (k r : ℕ)
    (hnorm : twistedProduct
      (pointEnd L (End.of (StandardRegularPrimeSchemeR8.Linear.morphism F L n p 1 b k)))
      (eta g) r = 1)
    (horder : orderOf (StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k) = r) :
    (StandardLinearRegularWordR8.word F n p (SpecialLinearGroup.toGL g)
      (if b then 1 else 0) k) ^ r = 1 := by
  let q := StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k
  have hc (x : SpecialLinearGroup (Fin n) F) :
      eta (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p q x) =
        pointEnd L (End.of (StandardRegularPrimeSchemeR8.Linear.morphism F L n p 1 b k))
          (eta x) := by
    change eta (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p
      (StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k) x) =
        eta x ≫ (StandardRegularPrimeSchemeR8.Linear.morphism F L n p 1 b k).hom.hom
    have hh := StandardSpecialSchemeCoordinatesR8.Linear.prime_point F L n p f hq 1 b k x
    change eta x ≫ (StandardRegularPrimeSchemeR8.Linear.morphism F L n p 1 b k).hom.hom = _ at hh
    simpa only [StandardLinearRegularWordR8.word,
      StandardLinearRegularExtensionR8.action_element, map_one, one_mul] using hh.symm
  exact regular_power_of_norm
    (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    SpecialLinearGroup.toGL eta
    (StandardSpecialSchemeCoordinatesR8.Linear.embedding_injective F L n p f hq)
    (pointEnd L (End.of (StandardRegularPrimeSchemeR8.Linear.morphism F L n p 1 b k))) q
    (StandardLinearRegularActionR8.square F (Fin n) p q) hc g r hnorm
    (horder ▸ pow_orderOf_eq_one q)
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L] [IsAlgClosed L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L) (n p f : ℕ)
  [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (hq : Nat.card F = p ^ f)
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq

theorem word_power_of_exact_norm (g : standardSU F K hquad n)
    (b : Bool) (k r : ℕ)
    (hnorm : twistedProduct
      (pointEnd L (End.of (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e 1 b k)))
      (eta g) r = 1)
    (horder : orderOf (StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k) = r) :
    (StandardUnitaryRegularWordR8.word F K hquad n p (toGU F K hquad n g)
      f (if b then 1 else 0) k) ^ r = 1 := by
  let q := StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k
  have hc (x : standardSU F K hquad n) :
      eta (StandardUnitaryRegularActionR8.specialAction F K hquad n p q x) =
        pointEnd L (End.of (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e 1 b k))
          (eta x) := by
    change eta (StandardUnitaryRegularActionR8.specialAction F K hquad n p
      (StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k) x) =
        eta x ≫ (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e 1 b k).hom.hom
    have hh := StandardSpecialSchemeCoordinatesR8.Unitary.prime_point F K L hquad e n p f hq 1 b k x
    change eta x ≫ (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e 1 b k).hom.hom = _ at hh
    simpa only [StandardUnitaryRegularWordR8.word,
      StandardUnitaryRegularExtensionR8.action_element, map_one, one_mul] using hh.symm
  exact regular_power_of_norm
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (toGU F K hquad n) eta
    (StandardSpecialSchemeCoordinatesR8.Unitary.embedding_injective F K L hquad e n p f hq)
    (pointEnd L (End.of (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e 1 b k))) q
    (StandardUnitaryRegularActionR8.square F K hquad n p q) hc g r hnorm
    (horder ▸ pow_orderOf_eq_one q)
end Unitary
end Feit.TypeARegularWordNormR36
