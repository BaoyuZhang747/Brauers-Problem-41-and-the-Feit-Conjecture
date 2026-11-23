import Feit.FiniteHeisenbergInductionR3
import Feit.FiniteHeisenbergIsomorphismR3

/-! Heisenberg induction through an actual injective group inclusion.
The ambient subgroups are literal images and both inducing characters are
the original characters transported by the corresponding image equivalences.
No character equality or normalized induction identity is an input. -/

noncomputable section
namespace Feit.EmbeddedHeisenbergInductionR3
open scoped commutatorElement

variable {U G : Type*} [Group U] [Group G] (j : U →* G) (hj : Function.Injective j)

def upperEquiv : U ≃* j.range :=
  MulEquiv.ofBijective j.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hj, j.rangeRestrict_surjective⟩

variable (N : Subgroup U)

def imageNormal : Subgroup j.range := N.map (upperEquiv j hj).toMonoidHom

theorem imageNormal_mem (u : U) : upperEquiv j hj u ∈ imageNormal j hj N ↔ u ∈ N := by
  constructor
  · rintro ⟨v, hv, he⟩
    exact (upperEquiv j hj).injective he ▸ hv
  · intro hu
    exact ⟨u, hu, rfl⟩

def normalEquiv : N ≃* imageNormal j hj N :=
  N.equivMapOfInjective (upperEquiv j hj).toMonoidHom (upperEquiv j hj).injective

theorem normalEquiv_restriction : normalEquiv j hj N =
    FiniteHeisenbergIsomorphismR3.restriction N (imageNormal j hj N)
      (upperEquiv j hj) (imageNormal_mem j hj N) := by
  ext n
  rfl

def ambientNormal : Subgroup G := (imageNormal j hj N).map j.range.subtype

theorem ambientNormal_eq : ambientNormal j hj N = N.map j := by
  change (N.map (upperEquiv j hj).toMonoidHom).map j.range.subtype = N.map j
  rw [Subgroup.map_map]
  rfl

def ambientEquiv : N ≃* ambientNormal j hj N :=
  (normalEquiv j hj N).trans
    (FiniteHeisenbergInductionR3.normalEquiv j.range (imageNormal j hj N))

@[simp] theorem ambientEquiv_val (n : N) : (ambientEquiv j hj N n : G) = j n := rfl

variable (θ : N →* ℂˣ)

def imageTheta : imageNormal j hj N →* ℂˣ := θ.comp (normalEquiv j hj N).symm.toMonoidHom

def ambientTheta : ambientNormal j hj N →* ℂˣ := θ.comp (ambientEquiv j hj N).symm.toMonoidHom

@[simp] theorem ambientTheta_original (n : N) :
    ambientTheta j hj N θ (ambientEquiv j hj N n) = θ n := by
  change θ ((ambientEquiv j hj N).symm (ambientEquiv j hj N n)) = θ n
  rw [MulEquiv.symm_apply_apply]

theorem imageTheta_compatible (n : N) :
    imageTheta j hj N θ (FiniteHeisenbergIsomorphismR3.restriction N (imageNormal j hj N)
      (upperEquiv j hj) (imageNormal_mem j hj N) n) = θ n := by
  rw [← normalEquiv_restriction]
  change θ ((normalEquiv j hj N).symm (normalEquiv j hj N n)) = θ n
  rw [MulEquiv.symm_apply_apply]

variable [N.Normal]

instance imageNormal_normal : (imageNormal j hj N).Normal :=
  Subgroup.Normal.map inferInstance _ (upperEquiv j hj).surjective

variable [Finite U]
    (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
    (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
    (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)

local notation "η" => FiniteHeisenbergCharacterR2.character N θ hinv hcomm hradical

/-- The same original irreducible on its actual ambient image. -/
def imageEta : Irr j.range := VirtualFiberProduct.pullbackIrr (upperEquiv j hj).symm η

@[simp] theorem imageEta_original (u : U) : imageEta j hj N θ hinv hcomm hradical (upperEquiv j hj u) = η u := by
  rw [imageEta, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]

@[simp] theorem imageEta_degree : (imageEta j hj N θ hinv hcomm hradical).degree = (η).degree :=
  VirtualFiberProduct.pullbackIrr_degree _ _

@[simp] theorem imageEta_field : (imageEta j hj N θ hinv hcomm hradical).field = (η).field :=
  VirtualCentralizer.pullbackIrr_field _ _

variable [Finite G]

/-- Normalized induction in the actual ambient group under an injective
inclusion. The embedded normal subgroup is proved equal to N.map j. -/
theorem induced (g : G) :
    inducedCharacterFunction j.range (fun u => imageEta j hj N θ hinv hcomm hradical u) g =
      ((η).degree : ℂ)⁻¹ *
        inducedCharacterFunction (ambientNormal j hj N) (fun n => (ambientTheta j hj N θ n : ℂ)) g := by
  let hθ := imageTheta_compatible j hj N θ
  let hi := FiniteHeisenbergIsomorphismR3.target_invariant N (imageNormal j hj N)
    (upperEquiv j hj) (imageNormal_mem j hj N) θ (imageTheta j hj N θ) hθ hinv
  let hc := FiniteHeisenbergIsomorphismR3.target_commutator_mem N (imageNormal j hj N)
    (upperEquiv j hj) (imageNormal_mem j hj N) hcomm
  let hr := FiniteHeisenbergIsomorphismR3.target_radical N (imageNormal j hj N)
    (upperEquiv j hj) (imageNormal_mem j hj N) θ (imageTheta j hj N θ) hθ hcomm hradical
  have he := FiniteHeisenbergIsomorphismR3.transportedCharacter_eq_pullback N (imageNormal j hj N)
    (upperEquiv j hj) (imageNormal_mem j hj N) θ (imageTheta j hj N θ) hθ hinv hcomm hradical
  change FiniteHeisenbergCharacterR2.character (imageNormal j hj N) (imageTheta j hj N θ) hi hc hr =
    imageEta j hj N θ hinv hcomm hradical at he
  have h := FiniteHeisenbergInductionR3.induced j.range (imageNormal j hj N)
    (imageTheta j hj N θ) hi hc hr g
  rw [he, imageEta_degree] at h
  exact h

theorem inducedRepresentation_character [Fintype G] :
    (finiteInducedRepresentation j.range
      (imageEta j hj N θ hinv hcomm hradical).realization.representation).character =
      fun g => ((η).degree : ℂ)⁻¹ *
        inducedCharacterFunction (ambientNormal j hj N) (fun n => (ambientTheta j hj N θ n : ℂ)) g := by
  rw [finiteInducedRepresentation_character]
  change inducedCharacterFunction j.range
    (imageEta j hj N θ hinv hcomm hradical).realization.character = _
  rw [Irr.realization_character]
  funext g
  exact induced j hj N θ hinv hcomm hradical g

end Feit.EmbeddedHeisenbergInductionR3
