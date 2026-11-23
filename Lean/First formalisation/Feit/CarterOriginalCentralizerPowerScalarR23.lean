import Feit.CyclicLiftCentralizerScalarR23
import Feit.CarterOriginalCorrectedPowerR23
import Feit.CarterInnerFieldPowerR22
import Feit.CarterOriginalCorrectedActionR16

/-! On the SAME original Carter carrier, a centralizing element at a Weyl-
return exponent belongs to the actual lower subgroup and acts by the SAME
scalar on Xi and the corrected coinduced carrier. Neither membership nor a
terminal scalar is supplied. The original condition u^m=1 remains explicit. -/
noncomputable section
namespace Feit.CarterOriginalCentralizerPowerScalarR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CyclicAutomorphismAmbient (Ambient normal generatorAut)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftCentralizerScalarR23 (lowerPower)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)

local notation "hg" => original_geometry C hstruct hroot hlevi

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

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (hg) (allBaseChoices C) J rho)
  (positiveRelativeGamma C (hg) (allBaseChoices C) J rho))

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem exists_common_scalar (g : G) (m : ℕ) (hweyl : u ^ m = 1)
    (hc : (SemidirectProduct.inl g * SemidirectProduct.inr (generatorAut F.phi ^ m) :
      Ambient F.phi) ∈ Subgroup.centralizer (normal F.phi : Set (Ambient F.phi)))
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    let c := (SemidirectProduct.inl g * SemidirectProduct.inr (generatorAut F.phi ^ m) :
      Ambient F.phi)
    let hcH := centralizer_power_mem_lower C hstruct hproduct F J u g m hweyl hc
    ∃ a : ℂˣ, Xi ⟨c, hcH⟩ = (a : ℂ) • (1 : Module.End ℂ (Fin d → ℂ)) ∧
      (CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho g).comp
        (CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
          (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ^ m) =
        (a : ℂ) • (1 : Module.End ℂ
          (standardInducedSpace C (standardGeometry C (hg)) J hJ rho)) := by
  intro c hcH
  letI : Representation.IsIrreducible rho := hirr
  let h := (hg).full b J hJ
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  have hgL : g ∈ C.levi J := by
    simpa only [c, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, map_one,
      MulAut.one_apply, mul_one] using
      centralizer_left_mem_levi C hstruct hproduct F J c hc
  let hp := CarterRepresentativeDefectR15.power_mem_levi C J u m hweyl
  let cg := lowerPower F.phi (C.levi J) (C.representative u) m hp ⟨g, hgL⟩
  have hcg : (cg : Ambient F.phi) = c :=
    CyclicLiftCentralizerScalarR23.lowerPower_val F.phi (C.levi J)
      (C.representative u) (F.fixes_representatives u) m hp ⟨g, hgL⟩
  have hc' : (cg : Ambient F.phi) ∈
      Subgroup.centralizer (normal F.phi : Set (Ambient F.phi)) := hcg.symm ▸ hc
  have hproj : ∀ l : C.levi J, LeviSplit.projection h (Subgroup.inclusion le_sup_left l) = l := by
    intro l
    exact ParabolicLeviProjectionR13.projection_levi
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      h.disjoint h.product l
  obtain ⟨a, ha⟩ := CyclicLiftCentralizerScalarR23.exists_lower_scalar
    F.phi (C.levi J) (C.representative u) rho Xi hext ⟨c, hcH⟩ hc
  refine ⟨a, ha, ?_⟩
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  have hv := CyclicLiftCentralizerScalarR23.coind_terminal_apply
    F.phi (C.levi J) (C.representative u) rho Xi hext
    (C.parabolic b J) le_sup_left (LeviSplit.projection h) hproj
    (F.fixes_representatives u) m hp ⟨g, hgL⟩ hc'
    (CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ^ m)
    (fun f x => CarterOriginalCorrectedPowerR23.corrected_pow_terminal
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu rho hirr hcusp Xi hext hpositive m hweyl z hz f x) f x
  have he : cg = ⟨c, hcH⟩ := Subtype.ext hcg
  have hs : Xi cg = (a : ℂ) • (1 : Module.End ℂ (Fin d → ℂ)) :=
    (congrArg Xi he).trans ha
  exact hv.trans (LinearMap.congr_fun hs (f.val x))

end Feit.CarterOriginalCentralizerPowerScalarR23
