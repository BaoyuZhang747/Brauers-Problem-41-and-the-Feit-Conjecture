import Feit.CyclicLeviFieldInductionR28
import Feit.CyclicLiftCharacterReturnR15
import Feit.CyclicAutomorphismSemilinearReturnR16

/-! The fixed prescribed Levi extension determines one coefficient line and
one pointwise return on the actual P/L/U coinduced carrier, before a constituent
is chosen. This only assembles accepted cyclic-source and semilinear APIs. -/
noncomputable section
namespace Feit.CyclicLeviFieldResponseR28
open ParabolicLeviProjectionR13 (inflate projection)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit)
open OriginalCoefficientQuotientReturnR15 (coordinate)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
  (hU : U.map phi.toMonoidHom = U) {d : ℕ}
  (rho : Representation ℂ L (Fin d → ℂ)) (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ (carrier phi L 1) (Fin d → ℂ))
  (hext : ∀ l : L, Xi (lowerHom phi L 1 l) = rho l)
  (gamma : ℂ ≃+* ℂ) (hfix : ∀ l : L, gamma (rho.character l) = rho.character l)

local notation "Z" => inflate P L U hLP hUP hdis hfactor rho
local notation "CP" => Representation.coindV P.subtype (Z)
local notation "R" => Representation.coind P.subtype (Z)
local notation "C" => CyclicLeviFieldInductionR28.fieldUnit
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext
local notation "E" => CyclicLeviFieldInductionR28.extension
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext
local notation "line" => transportedLine phi L 1 hL (Subgroup.one_mem _)
  (orderOf phi) rfl (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))

include hirr hfix in
theorem exists_return :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    ∃ nu : carrier phi L 1 ⧸ (lower phi L).subgroupOf (carrier phi L 1) →* ℂˣ,
      ∃ A : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ),
      ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP,
        (∀ h x, A (Xi h x) = (nu (QuotientGroup.mk'
          ((lower phi L).subgroupOf (carrier phi L 1)) h) : ℂ) • Xi h (A x)) ∧
        (∀ f : CP, ∀ x : S, (AC f).val x = A (f.val x)) ∧
        (∀ g f, AC (R g f) = R g (AC f)) ∧
        (∀ f : CP, AC ((Units.val C) f) =
          ((line) nu (CyclicAutomorphismAmbient.generator phi) : ℂ) • (Units.val C) (AC f)) ∧
        ∀ a f, AC (E a f) =
          ((line) nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) a) : ℂ) •
            E a (AC f) := by
  letI : Representation.IsIrreducible rho := hirr
  letI : Nontrivial rho.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) rho.asModule
  letI : Nontrivial (Fin d → ℂ) := rho.asModuleEquiv.symm.toEquiv.nontrivial
  have hd : 0 < d := by
    simpa only [Module.finrank_fin_fun] using
      (Module.finrank_pos : 0 < Module.finrank ℂ (Fin d → ℂ))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have he : coordinate (LinearEquiv.refl ℂ (Fin d → ℂ)) rho = rho := by
    apply MonoidHom.ext
    intro l
    apply LinearMap.ext
    intro x
    rfl
  have hs : coordinateScalarExtension (RingHom.id ℂ) rho = rho := by
    apply MonoidHom.ext
    intro l
    change Matrix.toLin' (LinearMap.toMatrix' (rho l)) = rho l
    exact Matrix.toLin'_toMatrix' (rho l)
  letI : Representation.IsIrreducible
      (coordinateScalarExtension (RingHom.id ℂ)
        (coordinate (LinearEquiv.refl ℂ (Fin d → ℂ)) rho)) := by
    rw [he, hs]
    exact hirr
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  obtain ⟨nu, A, _, hXi⟩ := CyclicLiftCharacterReturnR15.exists_source_return
    phi L 1 hL (Subgroup.one_mem _) Xi rho hext
    (LinearEquiv.refl ℂ (Fin d → ℂ)) (RingHom.id ℂ) gamma hfix
  let AC := CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv
    phi L 1 hL (Subgroup.one_mem _) Xi rho hext nu gamma A hXi P U hLP hUP hdis hfactor
  have hval (f : CP) (x : S) : (AC f).val x = A (f.val x) := by
    exact congrFun (CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv_value
      phi L 1 hL (Subgroup.one_mem _) Xi rho hext nu gamma A hXi
        P U hLP hUP hdis hfactor f) x
  have hnormal (g : S) (f : CP) : AC (R g f) = R g (AC f) :=
    CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv_right
      phi L 1 hL (Subgroup.one_mem _) Xi rho hext nu gamma A hXi
        P U hLP hUP hdis hfactor g f
  have hC (f : CP) : AC ((Units.val C) f) =
      ((line) nu (CyclicAutomorphismAmbient.generator phi) : ℂ) • (Units.val C) (AC f) := by
    apply Subtype.ext
    funext x
    change (AC ((Units.val C) f)).val x =
      ((line) nu (CyclicAutomorphismAmbient.generator phi) : ℂ) • ((Units.val C) (AC f)).val x
    rw [hval, CyclicLeviFieldInductionR28.field_value,
      CyclicLeviFieldInductionR28.field_value, hval,
      CyclicLiftQuotientR14.transportedLine_generator]
    exact CyclicLiftCarrierCoefficientReturnR14.sourceUnit_return
      phi L 1 hL (Subgroup.one_mem _) Xi nu gamma A hXi (f.val (phi.symm x))
  refine ⟨nu, A, AC, hXi, hval, hnormal, hC, ?_⟩
  intro a f
  apply CyclicAutomorphismSemilinearReturnR16.return_of_inl_generator
    phi gamma AC ((line) nu) E _ _ a f
  · intro g x
    rw [CyclicLeviFieldInductionR28.extension_inl]
    exact hnormal g x
  · intro x
    rw [CyclicLeviFieldInductionR28.extension_generator]
    exact hC x

end Feit.CyclicLeviFieldResponseR28
