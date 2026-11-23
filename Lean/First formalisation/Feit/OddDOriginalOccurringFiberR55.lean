import Feit.OddDOriginalCaseBMultiplicityOneR54
import Feit.VirtualDeterminant

/-! Original occurring-character fiber in odd_d_equal_cusps.tex334-338.
The same actual projector's derived character sum is fed to the retained
virtual coefficient/pairing theorem. The actual Lang conjugator connects
its only two occurring trace characters. Direct pullback by g means the
inverse-pullback left action of g inverse; no convention is changed.

The literal Clifford/scalar/index/Taylor and Lang dictionaries remain
INTERNAL. This closes the fiber census and rational conjugacy only, not
base-pair population, global enriched action/transport or full OddD. -/
noncomputable section
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalOccurringFiberR55

private theorem occurring_pair_census {J : Type*} [Group J] [Finite J]
    (f : J → ℂ) (chi psi : Irr J) (hne : chi ≠ psi)
    (hsum : f = fun b => chi b + psi b) :
    (∀ eta : Irr J, characterInnerProduct (eta : J → ℂ) f ≠ 0 ↔
      eta = chi ∨ eta = psi) ∧
    (∀ eta : Irr J, characterInnerProduct (eta : J → ℂ) f ≠ 0 →
      characterInnerProduct (eta : J → ℂ) f = 1) := by
  classical
  let v : VirtualCharacter J := Finsupp.single chi 1 + Finsupp.single psi 1
  have hv : VirtualCharacter.character v = f := by
    calc
      VirtualCharacter.character v = (fun b => chi b + psi b) := by simp [v]; rfl
      _ = f := hsum.symm
  have hp (eta : Irr J) : characterInnerProduct (eta : J → ℂ) f = (v eta : ℂ) := by
    rw [← hv, VirtualCharacter.coefficient_eq_pairing]
  have hcens (eta : Irr J) : characterInnerProduct (eta : J → ℂ) f ≠ 0 ↔
      eta = chi ∨ eta = psi := by
    rw [hp]
    by_cases h1 : chi = eta <;> by_cases h2 : psi = eta <;>
      simp [v, h1, h2, eq_comm]
  refine ⟨hcens, ?_⟩
  intro eta he
  rcases (hcens eta).mp he with rfl | rfl
  · rw [hp]
    simp [v, hne, Ne.symm hne]
  · rw [hp]
    simp [v, hne, Ne.symm hne]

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

variable (htotal : Module.finrank ℂ W = 2 * d)

include hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal in
/-- The SAME original projector has exactly the derived two occurring trace
characters. Each occurs once and is an actual rational-centralizer conjugate
of the first. No exhaustive census or fiber transitivity is an input. -/
theorem exists_original_occurring_fiber :
    ∃ r : F.eqLocus (MonoidHom.id C), ∃ chi psi : Irr B,
      chi ≠ psi ∧ chi.degree = d ∧ psi.degree = d ∧
      (∀ eta : Irr B,
        characterInnerProduct (eta : B → ℂ)
          (Representation.character (R.comp B.subtype)) ≠ 0 ↔ eta = chi ∨ eta = psi) ∧
      (∀ eta : Irr B,
        characterInnerProduct (eta : B → ℂ)
          (Representation.character (R.comp B.subtype)) ≠ 0 →
        characterInnerProduct (eta : B → ℂ)
          (Representation.character (R.comp B.subtype)) = 1) ∧
      (∀ b : B, psi b = chi ((MulAut.conjNormal r) b)) ∧
      (∀ eta : Irr B,
        characterInnerProduct (eta : B → ℂ)
          (Representation.character (R.comp B.subtype)) ≠ 0 →
        ∃ g : F.eqLocus (MonoidHom.id C),
          ∀ b : B, eta b = chi ((MulAut.conjNormal g) b)) := by
  classical
  obtain ⟨r, chi, psi, hc, hp, hne, hchar, _hc1, _hp1, htransport⟩ :=
    OddDOriginalCaseBMultiplicityOneR54.exists_original_multiplicity_free_pair
      F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      B R z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
  have hne' : Irr.ofOrdinary chi ≠ Irr.ofOrdinary psi := by
    intro he
    exact hne ((Irr.ofOrdinary_eq_iff chi psi).mp he)
  have hcens := occurring_pair_census
    (Representation.character (R.comp B.subtype))
    (Irr.ofOrdinary chi) (Irr.ofOrdinary psi) hne' hchar
  refine ⟨r, Irr.ofOrdinary chi, Irr.ofOrdinary psi, hne',
    ?_, ?_, hcens.1, hcens.2, htransport, ?_⟩
  · simpa only [Irr.degree_ofOrdinary] using hc
  · simpa only [Irr.degree_ofOrdinary] using hp
  · intro eta heta
    rcases (hcens.1 eta).mp heta with he | he
    · refine ⟨1, ?_⟩
      intro b
      rw [he]
      simp
    · refine ⟨r, ?_⟩
      intro b
      rw [he]
      exact htransport b

end Feit.OddDOriginalOccurringFiberR55
