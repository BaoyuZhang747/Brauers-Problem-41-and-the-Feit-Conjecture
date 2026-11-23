import Feit.B3MixedOriginalLowerCentreR51
import Feit.B3MixedOriginalLowerProperR51
import Feit.CyclicNormCarrier

/-! The faithful mixed lower source is constructed from the original short
SL2 root and long additive root INSIDE N. The actual central norm of h0
and the same chosen phase derive its power compatibility. The lower field,
central sign and properness are outputs, not assumed matching data. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalLowerDataR51
open scoped MatrixGroups
open CyclicNormCarrier B3MixedOriginalLowerCentreR51 B3MixedOriginalLowerProperR51

variable {F A : Type*} [Field F] [Group A] [Finite A]

theorem inside_proper (M N : Subgroup A) (hMN : M ≤ N)
    [IsMulCommutative M] (hnoncomm : ¬ IsMulCommutative N) : M < N := by
  apply lt_of_le_of_ne hMN
  intro he
  exact hnoncomm (he ▸ (inferInstance : IsMulCommutative M))

theorem original_faithful_data (N : Subgroup A) [N.Normal]
    (p : ℕ) [CharP F p] (hp : 0 < p) (hoddp : Odd p) (hoddF : (2 : F) ≠ 0)
    (shortRoot : SL(2, F) →* A) (hshort : Function.Injective shortRoot)
    (longRoot : Multiplicative F →* A) (hlong : Function.Injective longRoot)
    (hcomm : Commute (shortRoot FieldPrimeCyclicTwelveMatricesR32.quarter)
      (longRoot (Multiplicative.ofAdd (1 : F))))
    (huN : shortRoot FieldPrimeCyclicTwelveMatricesR32.quarter ∈ N)
    (hvN : longRoot (Multiplicative.ofAdd (1 : F)) ∈ N)
    (hnoncomm : ¬ IsMulCommutative N)
    (z : A) (hz : shortRoot (SL2BruhatCoordinatesR19.diagonal (-1 : F) (by simp)) = z)
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) p)
    (h0 : A) (r : ℕ) (hnorm : h0 ^ period N h0 = z ^ r)
    (t : cyclotomicClosureˣ)
    (hphase : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period N h0 = (-1 : ℂˣ) ^ r) :
    let u := shortRoot FieldPrimeCyclicTwelveMatricesR32.quarter
    let v := longRoot (Multiplicative.ofAdd (1 : F))
    let M := Subgroup.zpowers u ⊔ Subgroup.zpowers v
    M < N ∧ ∃ hzM : z ∈ M, ∃ hpowerM : h0 ^ period N h0 ∈ M, ∃ beta : M →* ℂˣ,
      beta ⟨z, hzM⟩ = -1 ∧
      (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period N h0 =
        beta ⟨h0 ^ period N h0, hpowerM⟩ ∧
      characterField (fun m => (beta m : ℂ)) = cyclotomicField (4 * p) := by
  dsimp only
  let u := shortRoot FieldPrimeCyclicTwelveMatricesR32.quarter
  let v := longRoot (Multiplicative.ofAdd (1 : F))
  let M := Subgroup.zpowers u ⊔ Subgroup.zpowers v
  obtain ⟨hzM, beta, _, _, hbz, hfield⟩ := original_faithful_lower
    p hp hoddp hoddF shortRoot hshort longRoot hlong hcomm z hz zeta hzeta
  have hMN : M ≤ N := sup_le (Subgroup.zpowers_le.mpr huN) (Subgroup.zpowers_le.mpr hvN)
  letI := pair_commutative u v hcomm
  have hproper : M < N := inside_proper M N hMN hnoncomm
  have hpowerM : h0 ^ period N h0 ∈ M := by rw [hnorm]; exact M.pow_mem hzM r
  have hbzUnit : beta ⟨z, hzM⟩ = (-1 : ℂˣ) := by
    apply Units.ext
    exact hbz
  have he : (⟨h0 ^ period N h0, hpowerM⟩ : M) = (⟨z, hzM⟩ : M) ^ r := Subtype.ext hnorm
  refine ⟨hproper, hzM, hpowerM, beta, hbzUnit, ?_, hfield⟩
  rw [he, map_pow, hbzUnit]
  exact hphase

end Feit.B3MixedOriginalLowerDataR51
