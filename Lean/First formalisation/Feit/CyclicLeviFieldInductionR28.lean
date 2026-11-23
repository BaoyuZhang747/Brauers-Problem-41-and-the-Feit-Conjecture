import Feit.CyclicLiftInflatedSourceR14
import Feit.CoinducedAutomorphismSupportR24
import Feit.CyclicLiftLeviInflationExplicitR25
import Feit.CyclicLiftCoinductionR25
import Feit.CyclicAmbientEquivalenceR14
import Feit.CoinducedSupportedExtensionR16

/-! The prescribed Xi on actual L<E> induces the literal field operator on
Ind_P^S rho and its actual cyclic ambient extension. This is the P/L/U form
of the accepted split-carrier adapters, using the same generic projection,
coinduction and cyclic-representation APIs. It has no root-datum or new cited
background input, so it applies to the original twisted fixed-point carrier. -/
noncomputable section
namespace Feit.CyclicLeviFieldInductionR28
open Representation ParabolicLeviProjectionR13
open CyclicAutomorphismAmbient (Ambient generatorAut)
open CyclicLiftGeometryR14 (lift)
open CyclicLiftQuotientR14 (carrier generator)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit action raw)
open CoinducedAutomorphismTransportR13 (subgroupEquiv)

variable {S V : Type*} [Group S] [Fintype S]
  [AddCommGroup V] [Module ℂ V]
  (phi : MulAut S) (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
  (hU : U.map phi.toMonoidHom = U)
  (rho : Representation ℂ L V)
  (Xi : Representation ℂ (carrier phi L 1) V)
  (hext : ∀ l : L, Xi (lowerHom phi L 1 l) = rho l)

local notation "Z" => inflate P L U hLP hUP hdis hfactor rho
local notation "CP" => Representation.coindV P.subtype (Z)
local notation "R" => Representation.coind P.subtype (Z)
local notation "T" => LinearMap.GeneralLinearGroup.toLinearEquiv (sourceUnit phi L 1 Xi)
local notation "XiP" => CyclicLiftLeviInflationExplicitR25.inflation
  phi P L U hLP hUP hdis hfactor hP hL hU Xi

private theorem action_one : action phi (lift phi (1 : S)) = phi := by
  rw [CyclicLiftSourceTransportR14.action_lift, map_one, one_mul]

include hext hL hU in
theorem inflated_covariance (p : P) (v : V) :
    T ((Z) p v) = (Z) (subgroupEquiv phi P P hP p) (T v) := by
  have hP' : P.map (action phi (lift phi (1 : S))).toMonoidHom = P := by
    rw [action_one]
    exact hP
  have hU' : ∀ x ∈ U, action phi (lift phi (1 : S)) x ∈ U := by
    intro x hx
    rw [action_one, ← hU]
    exact ⟨x, hx, rfl⟩
  have h := CyclicLiftInflatedSourceR14.source_inflate_covariance
    phi L 1 hL (Subgroup.one_mem _) Xi rho hext
    P U P U hLP hUP hdis hfactor hLP hUP hdis hfactor hP' hU' p v
  change (sourceUnit phi L 1 Xi).val ((Z) p v) =
    (Z) (subgroupEquiv phi P P hP p) ((sourceUnit phi L 1 Xi).val v)
  simpa only [action_one] using h

def fieldUnit : (Module.End ℂ CP)ˣ :=
  CoinducedAutomorphismSupportR24.transportUnit phi P hP (Z) (T)
    (inflated_covariance phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext)

local notation "C" => fieldUnit phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext

theorem field_value (f : CP) (x : S) :
    ((C).val f).val x = (sourceUnit phi L 1 Xi).val (f.val (phi.symm x)) := rfl

theorem field_raw_value (f : CP) : ((C).val f).val = raw phi L 1 Xi f.val := by
  funext x
  simpa only [CyclicLiftSourceTransportR14.raw_apply, map_one, one_mul] using
    field_value phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext f x

theorem field_pow_value (n : ℕ) (f : CP) :
    (((C).val ^ n) f).val = (raw phi L 1 Xi ^ n) f.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      field_raw_value, ih]

theorem field_period : C ^ orderOf phi = 1 := by
  apply Units.ext
  change (C).val ^ orderOf phi = 1
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [field_pow_value]
  have hlevi (l : L) : (Z) ⟨(l : S), hLP l.property⟩ = rho l :=
    inflate_levi P L U hLP hUP hdis hfactor rho l
  have h := CyclicLiftSourceTransportR14.raw_power phi L 1 Xi P hLP rho (Z)
    hext hlevi (orderOf phi) rfl (map_one phi)
    (by simpa only [one_pow] using L.one_mem) f
  simpa only [one_pow, map_one, Module.End.one_apply] using h

theorem field_conjugation (g : S) : (C).val * (R) g * (C).inv = (R) (phi g) := by
  have hc := CoinducedAutomorphismSupportR24.transportUnit_covariance phi P hP (Z) (T)
    (inflated_covariance phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext) g
  change (C).val * (R) g = (R) (phi g) * (C).val at hc
  rw [hc, mul_assoc, (C).val_inv, mul_one]

def extension : Representation ℂ (Ambient phi) CP :=
  CyclicAutomorphismRepresentationR14.representation phi (R) (C)
    (field_conjugation phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext)
    (field_period phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext)

local notation "Ext" => extension phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext

theorem extension_inl (g : S) : (Ext) (SemidirectProduct.inl g) = (R) g :=
  CyclicAutomorphismRepresentationR14.representation_inl _ _ _ _ _ g

theorem extension_generator :
    (Ext) (CyclicAutomorphismRepresentationR14.generatorElement phi) = (C).val :=
  CyclicAutomorphismRepresentationR14.representation_generator _ _ _ _ _

include hext in
theorem inflation_restriction : (XiP).comp (lowerHom phi P 1) = Z := by
  apply MonoidHom.ext
  exact CyclicLiftLeviInflationExplicitR25.inflation_lowerHom
    phi P L U hLP hUP hdis hfactor hP hL hU Xi rho hext

def restrictionEquiv : Representation.coindV (carrier phi P 1).subtype (XiP) ≃ₗ[ℂ] CP :=
  (CyclicLiftCoinductionR25.restrictionEquiv phi P hP (XiP)).trans
    (LinearEquiv.ofEq _ _ (congrArg (Representation.coindV P.subtype)
      (inflation_restriction phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext)))

local notation "j" => restrictionEquiv phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext

theorem restrictionEquiv_apply
    (f : Representation.coindV (carrier phi P 1).subtype (XiP)) (x : S) :
    ((j) f).val x = f.val (SemidirectProduct.inl x) := rfl

theorem restriction_normal (g : S)
    (f : Representation.coindV (carrier phi P 1).subtype (XiP)) :
    (j) (Representation.coind (carrier phi P 1).subtype (XiP) (SemidirectProduct.inl g) f) =
      (Ext) (SemidirectProduct.inl g) ((j) f) := by
  rw [extension_inl]
  apply Subtype.ext
  funext x
  change f.val (SemidirectProduct.inl x * SemidirectProduct.inl g) =
    f.val (SemidirectProduct.inl (x * g))
  rw [map_mul]

theorem restriction_generator
    (f : Representation.coindV (carrier phi P 1).subtype (XiP)) :
    (j) (Representation.coind (carrier phi P 1).subtype (XiP)
      (CyclicAutomorphismRepresentationR14.generatorElement phi) f) =
      (Ext) (CyclicAutomorphismRepresentationR14.generatorElement phi) ((j) f) := by
  rw [extension_generator]
  apply Subtype.ext
  funext x
  rw [field_value]
  change f.val (SemidirectProduct.inl x * SemidirectProduct.inr (generatorAut phi)) =
    (sourceUnit phi L 1 Xi).val (f.val (SemidirectProduct.inl (phi.symm x)))
  have h := CyclicLiftCoinductionR25.restriction_generator_apply phi P hP (XiP) f x
  change f.val (SemidirectProduct.inl x * SemidirectProduct.inr (generatorAut phi)) =
    (XiP) (generator phi P 1) (f.val (SemidirectProduct.inl (phi.symm x))) at h
  rw [CyclicLiftLeviInflationExplicitR25.inflation_generator] at h
  exact h

def coinductionEquiv : Representation.Equiv
    (Representation.coind (carrier phi P 1).subtype (XiP)) (Ext) :=
  CyclicAmbientEquivalenceR14.equiv phi _ _ (j)
    (restriction_normal phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext)
    (restriction_generator phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext)

def inductionEquiv : Representation.Equiv
    (Representation.ind (carrier phi P 1).subtype (XiP)) (Ext) :=
  (FiniteIndexInductionEquiv.equiv (carrier phi P 1) (XiP)).trans
    (coinductionEquiv phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext)

theorem inductionEquiv_apply
    (f : Representation.IndV (carrier phi P 1).subtype (XiP)) (x : S) :
    (inductionEquiv phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext f).val x =
      (FiniteIndexInductionEquiv.equiv (carrier phi P 1) (XiP) f).val
        (SemidirectProduct.inl x) := rfl

end Feit.CyclicLeviFieldInductionR28
