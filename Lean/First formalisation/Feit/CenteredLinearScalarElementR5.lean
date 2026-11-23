import Feit.CenteredLinearEmbeddedPairR3
import Feit.SourceLinearStaircaseIsotypicR3
import Feit.EmbeddedCoprimeProjectorR4

/-!
The literal scalar on one centered Jordan string.  Its determinant condition
is x^lengths(s₀)=1; no length-one assumption is used.  The actual lower
stabilizer and U2 normalizer membership, and preservation of the original
theta, follow from the already proved matrix datum action.

This is the linear geometry in unequal_staircases.tex 252–261 (and the
corresponding uniform scalar construction).  It does not identify source
characters, prove their multiplicities, or evaluate beta.  The single-string
case is allowed and gives the scalar matrix; no two-factor centralizer claim
is made.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredLinearScalarElementR5
open CenteredJordanSumR2 CenteredBlockScalarCentralizerR3
open CenteredInvertibleCentralizerR3 CenteredLinearEmbeddedPairR3
open EmbeddedHeisenbergInductionR3

variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S)

def coordinates (x : Kˣ) : S → Kˣ := fun s => if s = s₀ then x else 1

def scalarHom : Kˣ →* (Matrix (Index lengths) (Index lengths) K)ˣ :=
  (scalarUnitHom lengths).comp
    { toFun := coordinates K s₀
      map_one' := by ext s; simp [coordinates]
      map_mul' := by intros; ext s; simp [coordinates]; split_ifs <;> simp }

@[simp] theorem scalarHom_entry (x : Kˣ) (s : S) (i : Fin (lengths s)) :
    (scalarHom K lengths s₀ x).val ⟨s, i⟩ ⟨s, i⟩ =
      if s = s₀ then (x : K) else 1 := by
  change blockScalar lengths (fun s => ((coordinates K s₀ x s : Kˣ) : K)) _ _ = _
  rw [blockScalar_entry]
  by_cases h : s = s₀ <;> simp [coordinates, h]

theorem scalarHom_det (x : Kˣ) :
    (scalarHom K lengths s₀ x).val.det = (x : K) ^ lengths s₀ := by
  change (scalarUnit lengths (coordinates K s₀ x)).val.det = _
  rw [det_scalarUnit]
  classical
  rw [Finset.prod_eq_single s₀]
  · simp [coordinates]
  · intro s _ hs
    simp [coordinates, hs]
  · simp

def special (x : Kˣ) (hx : x ^ lengths s₀ = 1) :
    Matrix.SpecialLinearGroup (Index lengths) K :=
  ⟨(scalarHom K lengths s₀ x).val, by
    rw [scalarHom_det]
    exact congrArg (fun u : Kˣ => (u : K)) hx⟩

@[simp] theorem toGL_special (x : Kˣ) (hx : x ^ lengths s₀ = 1) :
    Matrix.SpecialLinearGroup.toGL (special K lengths s₀ x hx) =
      scalarHom K lengths s₀ x := Units.ext rfl

def datumStabilizer (x : Kˣ) : CenteredLinearPairStabilizerR3.stabilizer K lengths := by
  refine ⟨scalarHom K lengths s₀ x, ?_⟩
  apply (GradedMatrixDatumActionR3.mem_stabilizer_datum_iff K (Index lengths)
    (weights lengths) (shiftOperator lengths K) _).mpr
  exact ⟨blockScalar_mem_grade lengths (fun s => ((coordinates K s₀ x s : Kˣ) : K)),
    blockScalar_commutes lengths (fun s => ((coordinates K s₀ x s : Kˣ) : K))⟩

variable [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  (x : Kˣ) (hx : x ^ lengths s₀ = 1)

theorem special_mem_lower :
    special K lengths s₀ x hx ∈ SourceLinearStaircaseIsotypicR3.lower K lengths p := by
  have hp := stabilizer_mem_pair K lengths p (datumStabilizer K lengths s₀ x)
  have he : LinearMatrixConjugationR3.specialLinear (datumStabilizer K lengths s₀ x).val =
      MulAut.conj (special K lengths s₀ x hx) := by
    rw [show (datumStabilizer K lengths s₀ x).val =
      Matrix.SpecialLinearGroup.toGL (special K lengths s₀ x hx) from
        (toGL_special K lengths s₀ x hx).symm]
    apply MulEquiv.ext
    intro u
    exact LinearMatrixConjugationR3.specialLinear_inner _ u
  rw [he] at hp
  obtain ⟨hU, hη⟩ := (EmbeddedPairAutomorphismsR3.mem_pairStabilizer_iff _ _ _).mp hp
  have hn : special K lengths s₀ x hx ∈ Subgroup.normalizer
      ((embeddedUpper K lengths) : Set (Matrix.SpecialLinearGroup (Index lengths) K)) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro g
    exact (hU g).symm
  refine ⟨⟨⟨special K lengths s₀ x hx, hn⟩, ?_⟩, rfl⟩
  apply (Irr.automorphism_eq_self_iff _ _).mpr
  intro u
  exact hη u

def lowerElement : SourceLinearStaircaseIsotypicR3.lower K lengths p :=
  ⟨special K lengths s₀ x hx, special_mem_lower K lengths s₀ p x hx⟩

abbrev normalImage := ambientNormal (inclusion K lengths) (inclusion_injective K lengths)
  (CenteredUnipotentHeisenbergR2.normal K lengths)

abbrev normalCharacter : normalImage K lengths →* ℂˣ :=
  ambientTheta (inclusion K lengths) (inclusion_injective K lengths)
    (CenteredUnipotentHeisenbergR2.normal K lengths)
    (CenteredUnipotentHeisenbergR2.theta K lengths p)

omit [Finite K] in
theorem normal_conjugation (v : CenteredUnipotentHeisenbergR2.normal K lengths) :
    inclusion K lengths
      (CenteredLinearPairStabilizerR3.normalAutomorphism K lengths
        (datumStabilizer K lengths s₀ x) v).val =
      special K lengths s₀ x hx * inclusion K lengths v.val *
        (special K lengths s₀ x hx)⁻¹ := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  simp only [map_mul, map_inv, toGL_special, toGL_inclusion]
  rfl

theorem special_mem_normalizer :
    special K lengths s₀ x hx ∈ Subgroup.normalizer
      ((normalImage K lengths) : Set (Matrix.SpecialLinearGroup (Index lengths) K)) := by
  rw [normalImage, ambientNormal_eq]
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(CenteredLinearPairStabilizerR3.normalAutomorphism K lengths
      (datumStabilizer K lengths s₀ x) ⟨v, hv⟩).val,
      (CenteredLinearPairStabilizerR3.normalAutomorphism K lengths
        (datumStabilizer K lengths s₀ x) ⟨v, hv⟩).property,
      normal_conjugation K lengths s₀ x hx ⟨v, hv⟩⟩
  · rintro ⟨v, hv, he⟩
    let w := (CenteredLinearPairStabilizerR3.normalAutomorphism K lengths
      (datumStabilizer K lengths s₀ x)).symm ⟨v, hv⟩
    refine ⟨w.val, w.property, ?_⟩
    have hw := normal_conjugation K lengths s₀ x hx w
    rw [MulEquiv.apply_symm_apply] at hw
    have hc : special K lengths s₀ x hx * inclusion K lengths w.val *
        (special K lengths s₀ x hx)⁻¹ =
        special K lengths s₀ x hx * g * (special K lengths s₀ x hx)⁻¹ := hw.symm.trans he
    exact (MulAut.conj (special K lengths s₀ x hx)).injective hc

def normalizerElement : Subgroup.normalizer
    ((normalImage K lengths) : Set (Matrix.SpecialLinearGroup (Index lengths) K)) :=
  ⟨special K lengths s₀ x hx, special_mem_normalizer K lengths s₀ x hx⟩

theorem normalCharacter_invariant (v : normalImage K lengths) :
    normalCharacter K lengths p
      ((normalImage K lengths).normalizerMonoidHom (normalizerElement K lengths s₀ x hx) v) =
      normalCharacter K lengths p v := by
  obtain ⟨w, rfl⟩ := (ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
    (CenteredUnipotentHeisenbergR2.normal K lengths)).surjective v
  have he : (normalImage K lengths).normalizerMonoidHom (normalizerElement K lengths s₀ x hx)
      (ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
        (CenteredUnipotentHeisenbergR2.normal K lengths) w) =
      ambientEquiv (inclusion K lengths) (inclusion_injective K lengths)
        (CenteredUnipotentHeisenbergR2.normal K lengths)
        (CenteredLinearPairStabilizerR3.normalAutomorphism K lengths
          (datumStabilizer K lengths s₀ x) w) := by
    apply Subtype.ext
    exact (normal_conjugation K lengths s₀ x hx w).symm
  rw [he]
  simp only [normalCharacter, ambientTheta_original]
  exact CenteredLinearPairStabilizerR3.theta_invariant K lengths p
    (datumStabilizer K lengths s₀ x) w

end Feit.CenteredLinearScalarElementR5
