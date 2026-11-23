import Feit.OrdinaryTwistDeterminant
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Basic

/-! The original tau=0 component application for equal cuspidal labels.
The actual Boolean normal form may describe C4 or C2 x C2. The generator
formulas fix the equal orthogonal labels and the graph-fixed type-A label;
the actual dual scalar geometry and precise GM equations then compute the
self-twists of the same character. The component and Jordan dictionaries
are internal applicability inputs. Ordinary restriction-packet cardinality
and the manuscript incidence cardinality are not asserted here. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddDOriginalComponentTwistsR55

variable {A O J : Type*} [Group A] [MulAction A (O × O × J)]
  (k g : A) (graph : O → O) (dual : J → J) (oddC : Bool)
  (cusp : O) (staircase : J)

def componentWord (bits : Bool × Bool) : A :=
  (if bits.1 then k else 1) * (if bits.2 then g else 1)

variable
  (hcoordinates : Function.Bijective (componentWord k g))
  (hk : ∀ (u v : O) (t : J), k • (u, v, t) = (graph u, graph v, t))
  (hg : ∀ (u v : O) (t : J), g • (u, v, t) =
    (if oddC then graph v else v, u, dual t))
  (hcusp : graph cusp = cusp) (hstaircase : dual staircase = staircase)

include hcoordinates hk hg hcusp hstaircase in
theorem original_label_fixed (a : A) :
    a • (cusp, cusp, staircase) = (cusp, cusp, staircase) := by
  have h_k : k • (cusp, cusp, staircase) = (cusp, cusp, staircase) := by
    rw [hk, hcusp]
  have h_g : g • (cusp, cusp, staircase) = (cusp, cusp, staircase) := by
    rw [hg, hcusp, hstaircase]
    cases oddC <;> rfl
  obtain ⟨⟨x, y⟩, hxy⟩ := hcoordinates.2 a
  rw [← hxy]
  cases x <;> cases y <;> simp [componentWord, mul_smul, h_k, h_g]

variable {Z D : Type*} {H : Type}
  [Group Z] [Group D] [Group H] [Finite H]
  (M : Subgroup H) [M.Normal]
  (iota : Z →* D) (F : MulAut D) (s : D)
  (lineEquiv : Z ≃* (H ⧸ M →* ℂˣ))
  (scalar : A →* Z) (representative : A → D)
  (character : D → (O × O × J) → Irr H)
  (hfixed : ∀ a, F (representative a) = representative a)
  (hrepresentative : ∀ a,
    representative a * s * (representative a)⁻¹ = iota (scalar a) * s)
  (hconjugation : ∀ a, F (representative a) = representative a → ∀ label,
    character (representative a * s * (representative a)⁻¹) (a • label) =
      character s label)
  (hcentral : ∀ z label h,
    character (iota z * s) label h =
      (lineEquiv z (QuotientGroup.mk' M h) : ℂ) * character s label h)

include hcoordinates hk hg hcusp hstaircase hfixed hrepresentative
  hconjugation hcentral in
theorem original_component_twist (a : A) :
    (character s (cusp, cusp, staircase)).twist
      ((lineEquiv (scalar a)).comp (QuotientGroup.mk' M)) =
        character s (cusp, cusp, staircase) := by
  have hlabel := original_label_fixed k g graph dual oddC cusp staircase
    hcoordinates hk hg hcusp hstaircase a
  have hconj := hconjugation a (hfixed a) (cusp, cusp, staircase)
  rw [hrepresentative a, hlabel] at hconj
  apply Irr.ext
  intro h
  rw [Irr.twist_apply]
  exact (hcentral (scalar a) (cusp, cusp, staircase) h).symm.trans
    (congrArg (fun chi : Irr H => chi h) hconj)

variable
  (hclass : ∀ z label,
    (character s label).twist ((lineEquiv z).comp (QuotientGroup.mk' M)) =
      character s label → ∃ u : D, u * (iota z * s) * u⁻¹ = s)
  (hscalarNormalForm : ∀ z : Z,
    (∃ u : D, u * (iota z * s) * u⁻¹ = s) → ∃ a : A, scalar a = z)

include hcoordinates hk hg hcusp hstaircase hfixed hrepresentative
  hconjugation hcentral hclass hscalarNormalForm in
theorem original_self_twist_iff (z : Z) :
    (character s (cusp, cusp, staircase)).twist
      ((lineEquiv z).comp (QuotientGroup.mk' M)) =
        character s (cusp, cusp, staircase) ↔ ∃ a : A, scalar a = z := by
  constructor
  · intro hz
    exact hscalarNormalForm z (hclass z (cusp, cusp, staircase) hz)
  · rintro ⟨a, rfl⟩
    exact original_component_twist k g graph dual oddC cusp staircase
      hcoordinates hk hg hcusp hstaircase M iota F s lineEquiv scalar
      representative character hfixed hrepresentative hconjugation hcentral a

include hcoordinates hk hg hcusp hstaircase hfixed hrepresentative
  hconjugation hcentral hclass hscalarNormalForm in
theorem original_self_twists_card (hscalar : Function.Injective scalar) :
    Nat.card {ell : H ⧸ M →* ℂˣ //
      (character s (cusp, cusp, staircase)).twist
        (ell.comp (QuotientGroup.mk' M)) = character s (cusp, cusp, staircase)} = 4 := by
  classical
  let target := {ell : H ⧸ M →* ℂˣ //
    (character s (cusp, cusp, staircase)).twist
      (ell.comp (QuotientGroup.mk' M)) = character s (cusp, cusp, staircase)}
  let f : A → target := fun a => ⟨lineEquiv (scalar a),
    original_component_twist k g graph dual oddC cusp staircase
      hcoordinates hk hg hcusp hstaircase M iota F s lineEquiv scalar
      representative character hfixed hrepresentative hconjugation hcentral a⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact hscalar (lineEquiv.injective (congrArg Subtype.val hab))
    · intro ell
      have he : (character s (cusp, cusp, staircase)).twist
          ((lineEquiv (lineEquiv.symm ell.val)).comp (QuotientGroup.mk' M)) =
            character s (cusp, cusp, staircase) := by
        simpa only [lineEquiv.apply_symm_apply] using ell.property
      obtain ⟨a, ha⟩ := (original_self_twist_iff k g graph dual oddC cusp staircase
        hcoordinates hk hg hcusp hstaircase M iota F s lineEquiv scalar
        representative character hfixed hrepresentative hconjugation hcentral
        hclass hscalarNormalForm (lineEquiv.symm ell.val)).mp he
      refine ⟨a, Subtype.ext ?_⟩
      exact (congrArg lineEquiv ha).trans (lineEquiv.apply_symm_apply ell.val)
  calc
    Nat.card target = Nat.card A := (Nat.card_congr (Equiv.ofBijective f hf)).symm
    _ = Nat.card (Bool × Bool) :=
      (Nat.card_congr (Equiv.ofBijective (componentWord k g) hcoordinates)).symm
    _ = 4 := by rw [Nat.card_eq_fintype_card]; decide

end Feit.OddDOriginalComponentTwistsR55
