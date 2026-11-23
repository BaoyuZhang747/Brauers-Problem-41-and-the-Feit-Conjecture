import Feit.FiniteDualOrbitPowersR3
import Feit.DualSchurCoefficientFieldR4

/-! The genuine orbit of the trivial torus character has degree one.
An actual partition on this orbit gives a full dual label. Its Fourier
power is exactly the coefficient extension of the old rational Green
power, proved from the trivial-character finite Fourier sum. -/

noncomputable section
open scoped BigOperators
namespace Feit.TrivialDualGreenLabelR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 BoundedPermutationOrbitsR3

section Label
variable {T : Type*} [Group T] (φ : MulAut T) (m : ℕ)
  (R : Type*) [CommRing R] [IsDomain R] [Finite (fixedTorus φ m)]

local instance (n : ℕ) : DecidableEq (BoundedDualOrbits φ m R n) := Classical.decEq _

theorem trivial_period :
    Function.minimalPeriod (characterFrobenius φ m R).toEquiv
      (1 : Characters φ m R) = 1 := by
  apply Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
  exact map_one (characterFrobenius φ m R)

def trivialOrbit (n : ℕ) (hn : 0 < n) : BoundedDualOrbits φ m R n :=
  ⟨Quotient.mk _ (1 : Characters φ m R), by
    rw [orbitDegree_mk, trivial_period]
    exact ⟨Nat.zero_lt_one, hn⟩⟩

@[simp] theorem trivialOrbit_val (n : ℕ) (hn : 0 < n) :
    (trivialOrbit φ m R n hn).val = Quotient.mk _ (1 : Characters φ m R) := rfl

@[simp] theorem trivial_degree (n : ℕ) (hn : 0 < n) :
    FiniteTorusDualLabelsR3.degree φ m R n (trivialOrbit φ m R n hn) = 1 :=
  trivial_period φ m R

def singleLabel (n : ℕ) (hn : 0 < n) (μ : YoungDiagram) (hμ : μ.card = n) :
    Labels φ m R n := by
  classical
  refine ⟨fun o => if o = trivialOrbit φ m R n hn then μ else ⊥, ?_⟩
  rw [Finset.sum_eq_single (trivialOrbit φ m R n hn)]
  · simpa only [if_pos rfl, ite_true, trivial_degree, one_mul] using hμ
  · intro o ho hne
    simp only [if_neg hne]
    exact Nat.mul_zero _
  · simp

@[simp] theorem singleLabel_apply (n : ℕ) (hn : 0 < n) (μ : YoungDiagram)
    (hμ : μ.card = n) (o : BoundedDualOrbits φ m R n) :
    (singleLabel φ m R n hn μ hμ).val o =
      if o = trivialOrbit φ m R n hn then μ else ⊥ := rfl

end Label

section Power
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
  [Finite (fixedTorus φ m)] (n : ℕ) (hn : 0 < n)
  [Fintype (BoundedOrbits φ.toEquiv n)]

theorem trivial_power (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n
      (trivialOrbit φ m ℂ n hn) j =
    MvPolynomial.map (algebraMap ℚ ℂ)
      (FiniteGreenAlphabetR3.transformedPower
        (BoundedPermutationOrbitsR3.degree φ.toEquiv) n j) := by
  classical
  letI : Finite (fixedTorus φ j) := hfinite j hj
  letI : Fintype (fixedTorus φ j) := Fintype.ofFinite _
  have hp := FiniteDualOrbitPowersR3.power_eq_of_representative
    L φ Q hφ hQ m hm hfinite n (trivialOrbit φ m ℂ n hn)
    1 rfl 1 (by ext; rfl) j hj (by simpa only [trivial_degree, one_mul] using hjn)
  simp only [FiniteTorusNormR3.inflate, MonoidHom.one_comp] at hp
  have hcast (r : ℕ) (hr : 0<r) (hrn : r≤n) (he : r=j) :
      (letI : Finite (fixedTorus φ r) := hfinite r hr
       letI : Fintype (fixedTorus φ r) := Fintype.ofFinite _
       fourierPower φ n r hr hrn (1 : fixedTorus φ r →* ℂˣ)) =
      fourierPower φ n j hj hjn (1 : fixedTorus φ j →* ℂˣ) := by
    subst r
    rfl
  have he :
      FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n
        (trivialOrbit φ m ℂ n hn) j =
      fourierPower φ n j hj hjn (1 : fixedTorus φ j →* ℂˣ) := by
    exact hp.trans (hcast _ _ _ (by rw [trivial_degree, one_mul]))
  rw [he, ← fourierPower_one_rational φ n j hj hjn]
  symm
  simpa only [MonoidHom.comp_one, map_one] using
    map_fourierPower φ n j hj hjn (algebraMap ℚ ℂ)
      (1 : fixedTorus φ j →* ℚˣ)

end Power
end Feit.TrivialDualGreenLabelR6
