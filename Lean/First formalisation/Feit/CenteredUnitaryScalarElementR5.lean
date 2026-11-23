import Feit.CenteredUnitaryScalarPairsR3
import Feit.SourceUnitaryStaircaseIsotypicR3
import Feit.EmbeddedPairAutomorphismsR3
import Feit.EmbeddedHeisenbergInductionR3

/-!
The literal one-string norm-one scalar in the original signed SU group.
Its determinant is x^lengths(s₀), so the root condition gives an actual SU
element.  Its lower-stabilizer and U2-image normalizer memberships and
preservation of the original theta are derived from the existing signed
matrix filtration actions.  All lengths are positive; none must be one.

This is unitary geometry for unequal_staircases.tex 252–261 and the same
uniform scalar construction.  No character multiplicity, scalar value,
two-factor centralizer, or source character-field result is assumed or
concluded.  The norm-one condition uses the actual quadratic conjugation.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredUnitaryScalarElementR5
open CenteredJordanSumR2 CenteredUnitaryCayleyR2 CenteredBlockScalarCentralizerR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryScalarGroupsR3
open CenteredUnitaryScalarPairsR3 CenteredUnitaryTransvectionsR3
open CenteredUnitaryNoncentralR3 EmbeddedHeisenbergInductionR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

def coordinates (x : normOneUnits F K hquad) : S → normOneUnits F K hquad :=
  fun s => if s = s₀ then x else 1

def scalarHom : normOneUnits F K hquad →* (SourceMatrix K lengths)ˣ :=
  (normOneScalarHom F K hquad lengths).comp
    { toFun := coordinates F K hquad s₀
      map_one' := by ext s; simp [coordinates]
      map_mul' := by intros; ext s; simp [coordinates]; split_ifs <;> simp }

@[simp] theorem scalarHom_entry (x : normOneUnits F K hquad)
    (s : S) (i : Fin (lengths s)) :
    (scalarHom F K hquad lengths s₀ x).val ⟨s, i⟩ ⟨s, i⟩ =
      if s = s₀ then (x.val : K) else 1 := by
  change blockScalar lengths (fun s => ((coordinates F K hquad s₀ x s).val : K)) _ _ = _
  rw [blockScalar_entry]
  by_cases h : s = s₀ <;> simp [coordinates, h]

theorem scalarHom_det (x : normOneUnits F K hquad) :
    (scalarHom F K hquad lengths s₀ x).val.det = (x.val : K) ^ lengths s₀ := by
  change (blockScalar lengths (fun s => ((coordinates F K hquad s₀ x s).val : K))).det = _
  rw [det_blockScalar]
  classical
  rw [Finset.prod_eq_single s₀]
  · simp [coordinates]
  · intro s _ hs
    simp [coordinates, hs]
  · simp

variable (hp : ∀ s, 0 < lengths s)
  (x : normOneUnits F K hquad) (hx : x ^ lengths s₀ = 1)

def special : specialUnitarySubgroup F K hquad lengths :=
  ⟨scalarHom F K hquad lengths s₀ x, by
    rw [mem_specialUnitarySubgroup]
    refine ⟨?_, ?_⟩
    · exact (CenteredUnitaryFiltrationR2.mem_unitarySubgroup F K hquad lengths _).mp
        (normOneScalarHom_mem F K hquad lengths hp (coordinates F K hquad s₀ x)).1
    · rw [scalarHom_det]
      exact congrArg (fun u : normOneUnits F K hquad => (u.val : K)) hx⟩

@[simp] theorem special_val : (special F K hquad lengths s₀ hp x hx).val =
    scalarHom F K hquad lengths s₀ x := rfl

abbrev inclusion := toSpecialUnitary F K hquad lengths 1 zero_lt_one

theorem upper_conjugation (u : CenteredUnitaryThetaRadicalR3.upper F K hquad lengths) :
    inclusion F K hquad lengths
      (scalarFiltration F K hquad lengths (coordinates F K hquad s₀ x) hp 1 zero_lt_one u) =
      special F K hquad lengths s₀ hp x hx * inclusion F K hquad lengths u *
        (special F K hquad lengths s₀ hp x hx)⁻¹ := by
  apply Subtype.ext
  rfl

local instance : Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem special_mem_lower : special F K hquad lengths s₀ hp x hx ∈
    SourceUnitaryStaircaseIsotypicR3.lower F K hquad lengths p := by
  have hpair : MulAut.conj (special F K hquad lengths s₀ hp x hx) ∈
      EmbeddedPairAutomorphismsR3.pairStabilizer
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
        (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p) := by
    apply EmbeddedPairAutomorphismsR3.mem_of_equiv _ _
      (UnipotentCharacterCoordinatesR3.specialUnitaryEquiv F K hquad lengths 1 zero_lt_one)
      (CenteredUnitaryHeisenbergR3.eta F K hquad lengths p)
      (SourceUnitaryStaircaseIsotypicR3.eta_original F K hquad lengths p)
      (MulAut.conj (special F K hquad lengths s₀ hp x hx))
      (scalarFiltration F K hquad lengths (coordinates F K hquad s₀ x) hp 1 zero_lt_one)
    · exact upper_conjugation F K hquad lengths s₀ hp x hx
    · exact CenteredUnitaryScalarPairsR3.eta_invariant F K hquad lengths
        (coordinates F K hquad s₀ x) hp p
  obtain ⟨hU, hη⟩ := (EmbeddedPairAutomorphismsR3.mem_pairStabilizer_iff _ _ _).mp hpair
  have hn : special F K hquad lengths s₀ hp x hx ∈ Subgroup.normalizer
      ((SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths) :
        Set (specialUnitarySubgroup F K hquad lengths)) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro g
    exact (hU g).symm
  refine ⟨⟨⟨special F K hquad lengths s₀ hp x hx, hn⟩, ?_⟩, rfl⟩
  apply (Irr.automorphism_eq_self_iff _ _).mpr
  intro u
  exact hη u

def lowerElement : SourceUnitaryStaircaseIsotypicR3.lower F K hquad lengths p :=
  ⟨special F K hquad lengths s₀ hp x hx,
    special_mem_lower F K hquad lengths s₀ hp x hx p⟩

abbrev normalImage := ambientNormal (inclusion F K hquad lengths)
  (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
  (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)

abbrev normalCharacter : normalImage F K hquad lengths →* ℂˣ :=
  ambientTheta (inclusion F K hquad lengths)
    (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)
    (CenteredUnitaryThetaRadicalR3.theta F K hquad lengths p)

theorem normal_conjugation (v : CenteredUnitaryThetaRadicalR3.normal F K hquad lengths) :
    inclusion F K hquad lengths
      (scalarNormal F K hquad lengths (coordinates F K hquad s₀ x) hp v).val =
      special F K hquad lengths s₀ hp x hx * inclusion F K hquad lengths v.val *
        (special F K hquad lengths s₀ hp x hx)⁻¹ := by
  apply Subtype.ext
  rfl

theorem special_mem_normalizer : special F K hquad lengths s₀ hp x hx ∈
    Subgroup.normalizer ((normalImage F K hquad lengths) :
      Set (specialUnitarySubgroup F K hquad lengths)) := by
  rw [normalImage, ambientNormal_eq]
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(scalarNormal F K hquad lengths (coordinates F K hquad s₀ x) hp ⟨v, hv⟩).val,
      (scalarNormal F K hquad lengths (coordinates F K hquad s₀ x) hp ⟨v, hv⟩).property,
      normal_conjugation F K hquad lengths s₀ hp x hx ⟨v, hv⟩⟩
  · rintro ⟨v, hv, he⟩
    let w := (scalarNormal F K hquad lengths (coordinates F K hquad s₀ x) hp).symm ⟨v, hv⟩
    refine ⟨w.val, w.property, ?_⟩
    have hw := normal_conjugation F K hquad lengths s₀ hp x hx w
    rw [MulEquiv.apply_symm_apply] at hw
    have hc : special F K hquad lengths s₀ hp x hx * inclusion F K hquad lengths w.val *
        (special F K hquad lengths s₀ hp x hx)⁻¹ =
        special F K hquad lengths s₀ hp x hx * g *
          (special F K hquad lengths s₀ hp x hx)⁻¹ := hw.symm.trans he
    exact (MulAut.conj (special F K hquad lengths s₀ hp x hx)).injective hc

def normalizerElement : Subgroup.normalizer ((normalImage F K hquad lengths) :
    Set (specialUnitarySubgroup F K hquad lengths)) :=
  ⟨special F K hquad lengths s₀ hp x hx,
    special_mem_normalizer F K hquad lengths s₀ hp x hx⟩

theorem normalCharacter_invariant (v : normalImage F K hquad lengths) :
    normalCharacter F K hquad lengths p
      ((normalImage F K hquad lengths).normalizerMonoidHom
        (normalizerElement F K hquad lengths s₀ hp x hx) v) =
      normalCharacter F K hquad lengths p v := by
  obtain ⟨w, rfl⟩ := (ambientEquiv (inclusion F K hquad lengths)
    (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)).surjective v
  have he : (normalImage F K hquad lengths).normalizerMonoidHom
      (normalizerElement F K hquad lengths s₀ hp x hx)
      (ambientEquiv (inclusion F K hquad lengths)
        (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
        (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths) w) =
      ambientEquiv (inclusion F K hquad lengths)
        (toSpecialUnitary_injective F K hquad lengths 1 zero_lt_one)
        (CenteredUnitaryThetaRadicalR3.normal F K hquad lengths)
        (scalarNormal F K hquad lengths (coordinates F K hquad s₀ x) hp w) := by
    apply Subtype.ext
    exact (normal_conjugation F K hquad lengths s₀ hp x hx w).symm
  rw [he]
  simp only [normalCharacter, ambientTheta_original]
  exact normalTheta_invariant F K hquad lengths (coordinates F K hquad s₀ x) hp p w

end Feit.CenteredUnitaryScalarElementR5
