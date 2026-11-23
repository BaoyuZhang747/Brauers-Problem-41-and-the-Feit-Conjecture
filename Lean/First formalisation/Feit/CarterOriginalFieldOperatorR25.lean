import Feit.CarterFieldSupportedFixedR24
import Feit.CyclicAutomorphismRepresentationR14

/-! The literal field-pullback operator of the prescribed Levi extension.
Its period and covariance give the actual cyclic ambient representation on
the original induced carrier, without a square normalization or a Hecke model. -/
noncomputable section
namespace Feit.CarterOriginalFieldOperatorR25
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftSourceTransportR14 (sourceUnit lowerHom raw)
open CyclicLiftQuotientR14 (carrier)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

local notation "Z" => standardInflated C hgeo J hJ rho
local notation "CP" => standardInducedSpace C hgeo J hJ rho
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J)) Z

def fieldUnit : (Module.End ℂ CP)ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (CarterFieldSupportedFixedR24.fieldEquiv C hgeo F J hJ rho Xi hext)

theorem field_value (f : CP) (x : G) :
    ((fieldUnit C hgeo F J hJ rho Xi hext).val f).val x =
      (sourceUnit F.phi (C.levi J) 1 Xi).val (f.val (F.phi.symm x)) :=
  CarterFieldSupportedFixedR24.fieldEquiv_apply C hgeo F J hJ rho Xi hext f x

theorem field_raw_value (f : CP) :
    ((fieldUnit C hgeo F J hJ rho Xi hext).val f).val =
      raw F.phi (C.levi J) 1 Xi f.val := rfl

theorem field_covariance (g : G) (f : CP) :
    (fieldUnit C hgeo F J hJ rho Xi hext).val (R g f) =
      R (F.phi g) ((fieldUnit C hgeo F J hJ rho Xi hext).val f) := by
  apply Subtype.ext
  funext x
  change ((fieldUnit C hgeo F J hJ rho Xi hext).val (R g f)).val x =
    ((fieldUnit C hgeo F J hJ rho Xi hext).val f).val (x * F.phi g)
  rw [field_value, field_value]
  change (sourceUnit F.phi (C.levi J) 1 Xi).val (f.val (F.phi.symm x * g)) = _
  rw [map_mul, F.phi.symm_apply_apply]

theorem field_pow_value (n : ℕ) (f : CP) :
    (((fieldUnit C hgeo F J hJ rho Xi hext).val ^ n) f).val =
      (raw F.phi (C.levi J) 1 Xi ^ n) f.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      field_raw_value, ih]

theorem field_period :
    fieldUnit C hgeo F J hJ rho Xi hext ^ orderOf F.phi = 1 := by
  apply Units.ext
  change (fieldUnit C hgeo F J hJ rho Xi hext).val ^ orderOf F.phi = 1
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  rw [field_pow_value]
  have hlevi (l : C.levi J) :
      Z ⟨(l : G), show (l : G) ∈ C.parabolic b J from (show C.levi J ≤ C.parabolic b J from le_sup_left) l.property⟩ = rho l := by
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    exact ParabolicLeviProjectionR13.inflate_levi
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho l
  have h := CyclicLiftSourceTransportR14.raw_power F.phi (C.levi J) 1 Xi
    (C.parabolic b J) le_sup_left rho Z hext hlevi (orderOf F.phi) rfl
    (map_one F.phi) (by simp only [one_pow]; exact (C.levi J).one_mem) f
  simpa only [one_pow, map_one, Module.End.one_apply] using h

theorem field_conjugation (g : G) :
    (fieldUnit C hgeo F J hJ rho Xi hext).val * R g *
      (fieldUnit C hgeo F J hJ rho Xi hext).inv = R (F.phi g) := by
  apply LinearMap.ext
  intro f
  change (fieldUnit C hgeo F J hJ rho Xi hext).val
    (R g ((fieldUnit C hgeo F J hJ rho Xi hext).inv f)) = R (F.phi g) f
  rw [field_covariance]
  have hc : (fieldUnit C hgeo F J hJ rho Xi hext).val
      ((fieldUnit C hgeo F J hJ rho Xi hext).inv f) = f :=
    congrArg (fun A : Module.End ℂ CP => A f)
      (fieldUnit C hgeo F J hJ rho Xi hext).val_inv
  exact congrArg (R (F.phi g)) hc

def extension : Representation ℂ (CyclicAutomorphismAmbient.Ambient F.phi) CP :=
  CyclicAutomorphismRepresentationR14.representation F.phi R
    (fieldUnit C hgeo F J hJ rho Xi hext)
    (field_conjugation C hgeo F J hJ rho Xi hext)
    (field_period C hgeo F J hJ rho Xi hext)

theorem extension_inl (g : G) :
    extension C hgeo F J hJ rho Xi hext (SemidirectProduct.inl g) = R g :=
  CyclicAutomorphismRepresentationR14.representation_inl _ _ _ _ _ g

theorem extension_generator :
    extension C hgeo F J hJ rho Xi hext
      (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
      (fieldUnit C hgeo F J hJ rho Xi hext).val :=
  CyclicAutomorphismRepresentationR14.representation_generator _ _ _ _ _

end Feit.CarterOriginalFieldOperatorR25
