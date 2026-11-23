import Feit.OddDOriginalRationalSwapR54
import Feit.OddDOriginalCaseBConstituentsR54

/-! The original case-B volume-to-constituent attachment. The ambient group
is literally the F-fixed subgroup of the original Clifford centralizer.
The Lang-corrected rational element and its action on the actual central
volume are constructed, not supplied. The same projector representation
then supplies two distinct occurring constituents with equal pairings.
Actual volume/scalar/commutator/index population remains internal. -/

noncomputable section
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalRationalConstituentsR54

variable {C Z0 W : Type*} [Group C] [Group Z0] {s : ℕ}
  (F : C →* C)

variable (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0)
  (hdelta : ¬ ∀ i j, delta i = delta j)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (OddDOriginalRationalSwapR54.dot delta v).val * volume v)
  (hcommVolume : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (OddDOriginalRationalSwapR54.dot v w).val)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (B : Subgroup (F.eqLocus (MonoidHom.id C))) [B.Normal] [Finite B]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
  (R : Representation ℂ (F.eqLocus (MonoidHom.id C)) W)
  (z : Z0 →* Subgroup.center B) (lambda : Z0 →* ℂˣ)
  (hscalar : ∀ c : Z0, (R.comp B.subtype) (z c : B) =
    (lambda c : ℂ) • (1 : Module.End ℂ W))
  (hcomm : ∀ u v : B, ⁅u, v⁆ ∈ Subgroup.center B)
  (hpair : ∀ u : B, u ∉ Subgroup.center B →
    ∃ v : B, ∃ c : Z0, (z c : B) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B).index = d ^ 2)
  (c0 : Z0) (hnegative : (lambda c0 : ℂ) = -1)
  (h : Subgroup.center B)
  (hbase : (((z c0 : B) : (F.eqLocus (MonoidHom.id C))) : C) = z0)
  (hvolume : (((h : B) : (F.eqLocus (MonoidHom.id C))) : C) = volume delta)

include hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume in
/-- Select the rational conjugator and its distinct actual constituents on
the same projector. No rational r or character-swap conclusion is input. -/
theorem exists_original_rational_constituents :
    ∃ r : (F.eqLocus (MonoidHom.id C)), ∃ chi psi : OrdinaryIrreducibleCharacter B,
      chi.degree = d ∧ psi.degree = d ∧
      chi.character ≠ psi.character ∧
      characterInnerProduct chi.character (Representation.character (R.comp B.subtype)) ≠ 0 ∧
      characterInnerProduct psi.character (Representation.character (R.comp B.subtype)) =
        characterInnerProduct chi.character (Representation.character (R.comp B.subtype)) ∧
      (∀ n : B, psi.character n = chi.character ((MulAut.conjNormal r) n)) := by
  classical
  obtain ⟨w, _hw, _hdw, t, _ht, hrF, _hhF, _hrz, _hro, hconj⟩ :=
    OddDOriginalRationalSwapR54.exists_original_rational_swap F Z hZ z0 hz0 hz02
      volume delta hdeltaEven hdelta hF hcommVolume hLang
  let r : (F.eqLocus (MonoidHom.id C)) := ⟨volume w * t, hrF⟩
  have hflip : (MulAut.conjNormal r) (h : B) = (z c0 : B) * (h : B) := by
    apply Subtype.ext
    apply Subtype.ext
    change (volume w * t) * (((h : B) : (F.eqLocus (MonoidHom.id C))) : C) * (volume w * t)⁻¹ =
      (((z c0 : B) : (F.eqLocus (MonoidHom.id C))) : C) * (((h : B) : (F.eqLocus (MonoidHom.id C))) : C)
    rw [hbase, hvolume]
    exact hconj
  refine ⟨r, ?_⟩
  exact OddDOriginalCaseBConstituentsR54.exists_original_conjugate_constituents
    B R z lambda hscalar hcomm hpair d hindex r c0 hnegative h hflip

end Feit.OddDOriginalRationalConstituentsR54
