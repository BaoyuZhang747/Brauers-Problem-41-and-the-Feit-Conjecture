import Feit.CarterInnerFieldPrimePartR23
import Feit.CyclicLiftCentralizerScalarR23
import Feit.CarterNormalCentralizerR22

/-! In the defining-prime-power order branch, the SAME original field action
has no nonidentity inner cyclic element. Hence its actual ambient centralizer
has trivial field coordinate and lies in the original lower subgroup.
The numerical branch remains explicit; no Weyl-period or general original
outer-faithfulness assertion is introduced. -/
noncomputable section
namespace Feit.CarterPrimePowerFieldCentralizerR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CyclicAutomorphismAmbient (Ambient normal)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hproduct : ReducedWordProductSignature C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (F : FieldAction C pin) (r : ℕ) (horder : orderOf F.phi = p ^ r)

include hstruct hproduct horder in
theorem cyclic_inner_eq_one (a : Subgroup.zpowers F.phi) (g : G)
    (hinner : a.val = MulAut.conj g) : a = 1 := by
  obtain ⟨m, hm⟩ :=
    (isOfFinOrder_of_finite F.phi).mem_powers_iff_mem_zpowers.mpr a.property
  have hd : p ^ r ∣ m :=
    CarterInnerFieldPrimePartR23.prime_power_dvd_exponent_of_inner
      C hstruct.2.2.2.2.1 pin (hproduct hstruct) F m g
      (hm.trans hinner) r (by simpa only [horder] using (dvd_refl (p ^ r)))
  have hp : F.phi ^ m = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by simpa only [horder] using hd)
  exact Subtype.ext (hm.symm.trans hp)

include hstruct hproduct horder in
theorem centralizer_right_eq_one (c : Ambient F.phi)
    (hc : c ∈ Subgroup.centralizer (normal F.phi : Set (Ambient F.phi))) :
    c.right = 1 := by
  exact cyclic_inner_eq_one C hstruct hproduct pin F r horder c.right c.left⁻¹
    (CyclicLiftCentralizerScalarR23.right_eq_conj_inv F.phi c hc)

include hstruct hproduct horder in
theorem centralizer_mem_lower (J : Finset I) (u : D.W) (c : Ambient F.phi)
    (hc : c ∈ Subgroup.centralizer (normal F.phi : Set (Ambient F.phi))) :
    c ∈ CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u) := by
  exact CarterNormalCentralizerR22.centralizer_trivial_right_mem_lower
    C hstruct hproduct pin F.phi J (C.representative u) c hc
    (centralizer_right_eq_one C hstruct hproduct pin F r horder c hc)

end Feit.CarterPrimePowerFieldCentralizerR23
