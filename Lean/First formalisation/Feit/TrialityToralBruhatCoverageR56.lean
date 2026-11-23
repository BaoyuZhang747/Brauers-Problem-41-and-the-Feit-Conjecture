import Feit.TwistedHarishChandraCommutantR28

/-! Toral specialization on the SAME absolute Weyl carrier and its graph action.
Q=W for the toral Levi, so the unique minimum is the given Weyl element.
Ordinary Bruhat coverage by actual normalizer representatives is converted to
the prescribed pinned section using the SAME normalizer quotient, kernel
T^F and T^F<=B^F. No split BN structure or support presentation is imported.
The original algebraic Weyl/normalizer/torus and pinning interpretation, and
published ordinary Bruhat coverage, remain precise application obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityToralBruhatCoverageR56
open TwistedHarishChandraCommutantR28

variable {W : Type*}

/-- Toral cosets are the actual absolute Weyl carrier itself. -/
def toralCosets (length : W → ℕ) (a : Equiv.Perm W)
    (hlen : ∀ w, length (a w) = length w) : CosetMinimumSource W W where
  coset := id
  length := length
  graphW := a
  graphQ := a
  graph_coset := fun _ => rfl
  graph_length := hlen
  unique_minimum := by
    intro q
    refine ⟨q, ⟨rfl, ?_⟩, ?_⟩
    · intro v hv
      change v = q at hv
      rw [hv]
    · intro w hw
      exact hw.1

theorem toral_minimum_eq (length : W → ℕ) (a : Equiv.Perm W)
    (hlen : ∀ w, length (a w) = length w) (w : W) :
    minimum (toralCosets length a hlen) w = w :=
  (minimum_spec (toralCosets length a hlen) w).1

variable {A : Type*} [Group A] [Group W]
  (length : W → ℕ) (a : Equiv.Perm W)
  (hlen : ∀ w, length (a w) = length w)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (a w))

local notation "D" => toralCosets length a hlen
local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "rep" => representative D F sigma gamma f hF lift hprime hgraph

/-- The minimum-based representative is the original pinned lift itself. -/
theorem representative_val (w : W) (hw : a w = w) :
    (rep w hw : A) = lift w := by
  change lift (minimum D w) = lift w
  rw [toral_minimum_eq]

/-- Ordinary Bruhat and the literal normalizer quotient give coverage by
this SAME pinned section. The torus defect is absorbed in the right Borel. -/
theorem pinned_bruhat
    (P T N : Subgroup S) (hTP : T ≤ P) (pi : N →* W)
    (hkernel : pi.ker = T.subgroupOf N)
    (hfixed : ∀ n : N, a (pi n) = pi n)
    (hnormalizer : ∀ w (hw : a w = w), rep w hw ∈ N)
    (hquotient : ∀ w (hw : a w = w), pi ⟨rep w hw, hnormalizer w hw⟩ = w)
    (hBruhat : ∀ g : S, ∃ n : N, ∃ p r : P,
      g = (p : S) * (n : S) * (r : S)) :
    ∀ g : S, ∃ w : W, ∃ hw : a w = w, ∃ p r : P,
      g = (p : S) * rep w hw * (r : S) := by
  intro g
  obtain ⟨n, p, r, hg⟩ := hBruhat g
  let w := pi n
  have hw : a w = w := hfixed n
  let v : N := ⟨rep w hw, hnormalizer w hw⟩
  have hv : pi v = pi n := hquotient w hw
  have hmem : v⁻¹ * n ∈ pi.ker := by
    change pi (v⁻¹ * n) = 1
    rw [map_mul, map_inv, hv, inv_mul_cancel]
  rw [hkernel] at hmem
  have ht : ((v⁻¹ * n : N) : S) ∈ T := hmem
  let t : P := ⟨((v⁻¹ * n : N) : S), hTP ht⟩
  have hn : (n : S) = rep w hw * (t : S) := by
    change (n : S) = (v : S) * ((v : S)⁻¹ * (n : S))
    exact (mul_inv_cancel_left _ _).symm
  refine ⟨w, hw, p, t * r, ?_⟩
  rw [hg, hn]
  change (p : S) * (rep w hw * (t : S)) * (r : S) =
    (p : S) * rep w hw * ((t : S) * (r : S))
  simp only [mul_assoc]

end Feit.TrialityToralBruhatCoverageR56
