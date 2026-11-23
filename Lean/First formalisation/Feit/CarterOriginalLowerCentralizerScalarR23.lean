import Feit.CyclicLiftCentralizerScalarR23
import Feit.CarterOriginalCorrectedPowerR23
import Feit.CarterInnerFieldPowerR22

/-! A centralizing original field power belongs to the SAME lower subgroup
at a Weyl-return exponent, and the SAME chosen extension acts by a unit scalar.
No coinduced terminal equation or upper scalar conclusion is used or asserted.
The original condition u^m=1 remains explicit. -/
noncomputable section
namespace Feit.CarterOriginalLowerCentralizerScalarR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicAutomorphismAmbient (Ambient normal generatorAut)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftCentralizerScalarR23 (lowerPower)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hproduct : ReducedWordProductSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (u : D.W)

include hstruct hproduct in
theorem centralizer_left_mem_levi (c : Ambient F.phi)
    (hc : c ∈ Subgroup.centralizer (normal F.phi : Set (Ambient F.phi))) :
    c.left ∈ C.levi J := by
  have ht := CarterInnerFieldPowerR22.cyclic_field_inner_implementer_mem_torus
    C hstruct.2.2.2.2.1 pin (hproduct hstruct) F c.right c.left⁻¹
    (CyclicLiftCentralizerScalarR23.right_eq_conj_inv F.phi c hc)
  have hgT : c.left ∈ D.T := by
    simpa only [inv_inv] using D.T.inv_mem ht
  exact (show D.T ≤ C.levi J from le_sup_left) hgT

include hstruct hproduct in
theorem centralizer_power_mem_lower (g : G) (m : ℕ) (hweyl : u ^ m = 1)
    (hc : (SemidirectProduct.inl g * SemidirectProduct.inr (generatorAut F.phi ^ m) :
      Ambient F.phi) ∈ Subgroup.centralizer (normal F.phi : Set (Ambient F.phi))) :
    (SemidirectProduct.inl g * SemidirectProduct.inr (generatorAut F.phi ^ m) :
      Ambient F.phi) ∈ CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u) := by
  have hgL : g ∈ C.levi J := by
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, map_one,
      MulAut.one_apply, mul_one] using
      centralizer_left_mem_levi C hstruct hproduct F J _ hc
  let hp := CarterRepresentativeDefectR15.power_mem_levi C J u m hweyl
  have hv := CyclicLiftCentralizerScalarR23.lowerPower_val F.phi (C.levi J)
    (C.representative u) (F.fixes_representatives u) m hp ⟨g, hgL⟩
  exact hv ▸ (lowerPower F.phi (C.levi J) (C.representative u) m hp ⟨g, hgL⟩).property

variable {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)

include hirr hext in
theorem exists_lower_scalar (g : G) (m : ℕ) (hweyl : u ^ m = 1)
    (hc : (SemidirectProduct.inl g * SemidirectProduct.inr (generatorAut F.phi ^ m) :
      Ambient F.phi) ∈ Subgroup.centralizer (normal F.phi : Set (Ambient F.phi))) :
    let c := (SemidirectProduct.inl g * SemidirectProduct.inr (generatorAut F.phi ^ m) :
      Ambient F.phi)
    let hcH := centralizer_power_mem_lower C hstruct hproduct F J u g m hweyl hc
    ∃ a : ℂˣ, Xi ⟨c, hcH⟩ = (a : ℂ) • (1 : Module.End ℂ (Fin d → ℂ)) := by
  intro c hcH
  letI : Representation.IsIrreducible rho := hirr
  exact CyclicLiftCentralizerScalarR23.exists_lower_scalar
    F.phi (C.levi J) (C.representative u) rho Xi hext ⟨c, hcH⟩ hc

end Feit.CarterOriginalLowerCentralizerScalarR23
