import Feit.CarterOriginalFieldOperatorR25
import Feit.CyclicLiftCharacterReturnR15
import Feit.CyclicAutomorphismSemilinearReturnR16

/-! One response of the prescribed original Levi extension acts pointwise on
the same induced carrier and returns the already defined literal field extension.
The source line and both semilinear maps precede every later constituent choice.
No rational square, transport family, primitive or field operator is selected. -/
noncomputable section
namespace Feit.CarterOriginalFieldResponseR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom sourceUnit)
open OriginalCoefficientQuotientReturnR15 (coordinate)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)
  (gamma : ℂ ≃+* ℂ) (hfix : ∀ l : C.levi J, gamma (rho.character l) = rho.character l)

local notation "Z" => standardInflated C hgeo J hJ rho
local notation "CP" => standardInducedSpace C hgeo J hJ rho
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J)) Z
local notation "Q" => CarterOriginalFieldOperatorR25.fieldUnit C hgeo F J hJ rho Xi hext
local notation "E" => CarterOriginalFieldOperatorR25.extension C hgeo F J hJ rho Xi hext

include hirr hfix in
theorem exists_return :
    letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    ∃ nu : carrier F.phi (C.levi J) 1 ⧸
        (lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1) →* ℂˣ,
      ∃ A : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ),
      ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP,
        (∀ h x, A (Xi h x) = (nu (QuotientGroup.mk'
          ((lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1)) h) : ℂ) •
            Xi h (A x)) ∧
        (∀ f : CP, ∀ x : G, (AC f).val x = A (f.val x)) ∧
        (∀ g f, AC (R g f) = R g (AC f)) ∧
        (∀ f : CP, AC ((Units.val Q) f) =
          (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
            (orderOf F.phi) rfl (map_one F.phi)
            (by simpa only [one_pow] using (C.levi J).one_mem) nu
              (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • (Units.val Q) (AC f)) ∧
        ∀ a f, AC (E a f) =
          (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
            (orderOf F.phi) rfl (map_one F.phi)
            (by simpa only [one_pow] using (C.levi J).one_mem) nu
              (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : ℂ) •
            E a (AC f) := by
  letI : Representation.IsIrreducible rho := hirr
  letI : Nontrivial rho.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) rho.asModule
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
  letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
  obtain ⟨nu, A, hlower, hXi⟩ := CyclicLiftCharacterReturnR15.exists_source_return
    F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) Xi rho hext
    (LinearEquiv.refl ℂ (Fin d → ℂ)) (RingHom.id ℂ) gamma hfix
  have hZ (p : C.parabolic b J) (v : Fin d → ℂ) : A (Z p v) = Z p (A v) :=
    hlower (LeviSplit.projection (StandardLeviSplits.full hgeo J hJ) p) v
  let AC := CoinducedSemilinearReturnR13.coindEquiv gamma A
    (Subgroup.subtype (C.parabolic b J)) Z hZ
  have hval (f : CP) (x : G) : (AC f).val x = A (f.val x) :=
    CoinducedSemilinearReturnR13.coindEquiv_apply gamma A
      (Subgroup.subtype (C.parabolic b J)) Z hZ f x
  have hnormal (g : G) (f : CP) : AC (R g f) = R g (AC f) :=
    CoinducedSemilinearReturnR13.coindEquiv_right gamma A
      (Subgroup.subtype (C.parabolic b J)) Z hZ g f
  have hQ (f : CP) : AC ((Units.val Q) f) =
      (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
        (orderOf F.phi) rfl (map_one F.phi)
        (by simpa only [one_pow] using (C.levi J).one_mem) nu
          (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • (Units.val Q) (AC f) := by
    apply Subtype.ext
    funext x
    change (AC ((Units.val Q) f)).val x =
      (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
        (orderOf F.phi) rfl (map_one F.phi)
        (by simpa only [one_pow] using (C.levi J).one_mem) nu
          (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • ((Units.val Q) (AC f)).val x
    rw [hval, CarterOriginalFieldOperatorR25.field_value,
      CarterOriginalFieldOperatorR25.field_value, hval,
      CyclicLiftQuotientR14.transportedLine_generator]
    exact CyclicLiftCarrierCoefficientReturnR14.sourceUnit_return
      F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) Xi nu gamma A hXi
      (f.val (F.phi.symm x))
  refine ⟨nu, A, AC, hXi, hval, hnormal, hQ, ?_⟩
  intro a f
  apply CyclicAutomorphismSemilinearReturnR16.return_of_inl_generator
    F.phi gamma AC
    (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
      (orderOf F.phi) rfl (map_one F.phi)
      (by simpa only [one_pow] using (C.levi J).one_mem) nu) E _ _ a f
  · intro g x
    rw [CarterOriginalFieldOperatorR25.extension_inl]
    exact hnormal g x
  · intro x
    rw [CarterOriginalFieldOperatorR25.extension_generator]
    exact hQ x

end Feit.CarterOriginalFieldResponseR25
