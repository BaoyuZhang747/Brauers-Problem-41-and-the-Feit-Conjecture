import Feit.EvenDTrialityTensorR43
import Feit.F4EqualVirtualProjectorR35

/-! The A2 branch of red:even-d4-triality uses two torus-only projections of
integer-valued total cohomological traces. Both retain their prescribed full
actor maps. The exact geometric restriction identities and Lusztig
transitivity coefficients are explicit inputs; the integral tensor, value
field, and squared multiplicity are constructed here. No projection on the
whole torus-by-actor group is performed. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace Feit.EvenDTrialityA2ProjectorR43
open VirtualFiberProduct F4EqualVirtualProjectorR35 IsotypicStabilizerTraceR2

variable {U L E GU CohLower : Type}
  [Group U] [Group L] [Group E] [Group GU] [Group CohLower]
  [Finite U] [Finite L] [Finite GU] [Finite CohLower]
  (pU : U →* E) (pL : L →* E)
  (TU : Subgroup GU) (TL : Subgroup CohLower) (etaU : Irr TU) (etaL : Irr TL)
  (jU : U →* stabilizer TU etaU) (jL : L →* stabilizer TL etaL)
  (omegaU : VirtualCharacter GU) (omegaL : VirtualCharacter CohLower)

local instance : Fintype TU := Fintype.ofFinite TU
local instance : Fintype TL := Fintype.ofFinite TL

/-- Project only the right tori, keep the full actor actions jU and jL,
and form the signed actual integral tensor on their common fibre group. -/
def projectedTensor (epsilon : ℤ) : VirtualCharacter (Ambient pU pL) :=
  epsilon • EvenDTrialityTensorR43.tensor pU pL
    (projected TU etaU jU omegaU) (projected TL etaL jL omegaL)

theorem projectedTensor_field
    (hintsU : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaU g = (z : ℂ))
    (hintsL : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaL g = (z : ℂ))
    (K : IntermediateField ℚ ℂ) (hetaU : etaU.field ≤ K) (hetaL : etaL.field ≤ K)
    (epsilon : ℤ) (x : Ambient pU pL) :
    VirtualCharacter.character
      (projectedTensor pU pL TU TL etaU etaL jU jL omegaU omegaL epsilon) x ∈ K := by
  simp only [projectedTensor, VirtualCharacter.character_zsmul, Pi.smul_apply, zsmul_eq_mul]
  apply K.mul_mem (K.intCast_mem epsilon)
  exact EvenDTrialityTensorR43.tensor_field pU pL _ _ K
    (values_mem_of_integer TU etaU jU omegaU hintsU K hetaU)
    (values_mem_of_integer TL etaL jL omegaL hintsL K hetaL) x

/-- The two literal restriction identities identify the projected traces with
R_T^S(eta) and R_T^M(eta). Their actual coefficients epsilon*m and m give
m squared on chi tensor conjugate(beta), with exactly one sign correction. -/
theorem projectedTensor_pairing
    (hdegreeU : etaU.degree = 1) (hdegreeL : etaL.degree = 1)
    (RU : VirtualCharacter pU.ker) (RL : VirtualCharacter pL.ker)
    (htraceU : ∀ n : pU.ker, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t⁻¹ *
      VirtualCharacter.character omegaU (inclusion TU etaU (jU n.val) * t) =
        VirtualCharacter.character RU n)
    (htraceL : ∀ n : pL.ker, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t⁻¹ *
      VirtualCharacter.character omegaL (inclusion TL etaL (jL n.val) * t) =
        VirtualCharacter.character RL n)
    (chi : Irr pU.ker) (beta : Irr pL.ker) (epsilon m : ℤ)
    (hepsilon : epsilon * epsilon = 1)
    (hupper : RU chi = epsilon * m) (hlower : RL beta = m) :
    characterInnerProduct
      (fun x : pU.ker × pL.ker => chi x.1 * star (beta x.2))
      (fun x => VirtualCharacter.character
        (projectedTensor pU pL TU TL etaU etaL jU jL omegaU omegaL epsilon)
        (normalInclusion pU pL x)) = ((m * m : ℤ) : ℂ) := by
  apply EvenDTrialityTensorR43.signed_normal_pairing pU pL _ _ chi beta epsilon m hepsilon
  · rw [restriction_pairing TU etaU jU omegaU hdegreeU pU.ker RU htraceU chi, hupper]
  · rw [restriction_pairing TL etaL jL omegaL hdegreeL pL.ker RL htraceL beta, hlower]

/-- In the middle label, the actual projected tensor gives four, while the
index-three induction of the geometric one-graph character gives three.
The same full invariant normal constituent is used in both terms. -/
theorem middle_label_correction
    (hdegreeU : etaU.degree = 1) (hdegreeL : etaL.degree = 1)
    (RU : VirtualCharacter pU.ker) (RL : VirtualCharacter pL.ker)
    (htraceU : ∀ n : pU.ker, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t⁻¹ *
      VirtualCharacter.character omegaU (inclusion TU etaU (jU n.val) * t) =
        VirtualCharacter.character RU n)
    (htraceL : ∀ n : pL.ker, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t⁻¹ *
      VirtualCharacter.character omegaL (inclusion TL etaL (jL n.val) * t) =
        VirtualCharacter.character RL n)
    (chi : Irr pU.ker) (beta : Irr pL.ker) (epsilon : ℤ)
    (hepsilon : epsilon * epsilon = 1)
    (hupper : RU chi = epsilon * 2) (hlower : RL beta = 2)
    (H2 : Subgroup (Ambient pU pL)) (hN2 : normal pU pL ≤ H2)
    (hindex : H2.index = 3)
    (theta : normal pU pL → ℂ)
    (htheta : ∀ x, theta (normalEquiv pU pL x) = chi x.1 * star (beta x.2))
    (hinv : ∀ g n, theta (conjugationAction (normal pU pL) g n) = theta n)
    (v2 : VirtualCharacter H2)
    (hpair2 : characterInnerProduct theta
      (fun n : normal pU pL => VirtualCharacter.character v2 ⟨n.val, hN2 n.property⟩) = 1)
    (K : IntermediateField ℚ ℂ)
    (hintsU : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaU g = (z : ℂ))
    (hintsL : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaL g = (z : ℂ))
    (hetaU : etaU.field ≤ K) (hetaL : etaL.field ≤ K)
    (hvalues2 : ∀ h, VirtualCharacter.character v2 h ∈ K) :
    ∃ v : VirtualCharacter (Ambient pU pL),
      (∀ x, VirtualCharacter.character v x ∈ K) ∧
      characterInnerProduct theta
        (fun n : normal pU pL => VirtualCharacter.character v n.val) = 1 := by
  let V := projectedTensor pU pL TU TL etaU etaL jU jL omegaU omegaL epsilon
  have hV : characterInnerProduct theta
      (fun n : normal pU pL => VirtualCharacter.character V n.val) = 4 := by
    rw [← VirtualFiberProduct.pairing_comp_equiv (normalEquiv pU pL)]
    simp only [htheta]
    have h := projectedTensor_pairing pU pL TU TL etaU etaL jU jL omegaU omegaL
      hdegreeU hdegreeL RU RL htraceU htraceL chi beta epsilon 2 hepsilon hupper hlower
    norm_num at h
    exact h
  have hI := EvenDCommonFibreInductionR43.normal_pairing_induced
    (normal pU pL) H2 hN2 theta hinv (VirtualCharacter.character v2)
  rw [hindex, hpair2] at hI
  refine ⟨V - EvenDCommonFibreInductionR43.induce H2 v2, ?_, ?_⟩
  · intro x
    change VirtualCharacter.characterAddHom (V - EvenDCommonFibreInductionR43.induce H2 v2) x ∈ K
    rw [map_sub]
    exact K.sub_mem
      (projectedTensor_field pU pL TU TL etaU etaL jU jL omegaU omegaL
        hintsU hintsL K hetaU hetaL epsilon x)
      (EvenDCommonFibreInductionR43.induce_values H2 v2 K hvalues2 x)
  · have hs : characterInnerProduct theta
        (fun n : normal pU pL => VirtualCharacter.character
          (V - EvenDCommonFibreInductionR43.induce H2 v2) n.val) =
        characterInnerProduct theta
          (fun n : normal pU pL => VirtualCharacter.character V n.val) -
        characterInnerProduct theta
          (fun n : normal pU pL => VirtualCharacter.character
            (EvenDCommonFibreInductionR43.induce H2 v2) n.val) := by
      change characterInnerProduct theta
        (fun n : normal pU pL => VirtualCharacter.characterAddHom
          (V - EvenDCommonFibreInductionR43.induce H2 v2) n.val) = _
      rw [map_sub]
      unfold characterInnerProduct
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
      rfl
    rw [hs, hV, EvenDCommonFibreInductionR43.induce_character, hI]
    norm_num

end Feit.EvenDTrialityA2ProjectorR43

