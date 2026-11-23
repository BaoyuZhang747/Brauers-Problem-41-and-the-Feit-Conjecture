import Feit.GaloisCompositum
import Feit.ProjectiveCochains
import Feit.OuterActions

/-!+# Semantic projective data for BKNT Definition 2.3

Source: arXiv:2507.19618v1, pp. 4--5. All groups, characters, factors,
scalar matrices and simultaneous return equations below are literal.
Projective functions are total on their ambient groups and constrained only
on the actual ordinary inertia set. Values off that set are irrelevant.
This avoids replacing an inertia group by the whole Galois-orbit group.

Return cochains and similarity matrices are allowed complex coefficients,
exactly as in Lemma 2.2; they are not assumed to be homomorphisms. The
projective representations themselves have cyclotomic-closure coefficients.
No existence theorem or comparison-to-bijection theorem is asserted here.
-/

noncomputable section
namespace Feit.BKNT

abbrev Galois := cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure

variable {G : Type*} [Group G] [Finite G]

/-- The literal simultaneous conjugation/Galois stabilizer equation.
The conjugation convention is the one used in BKNT Lemma 2.2. -/
def JointFix (N : Subgroup G) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N) (g : G) (σ : Galois) : Prop :=
  ∀ n : N, σ (θ.closureCharacter (conjugationAction N g n)) = θ.closureCharacter n

/-- Ordinary inertia, not the stabilizer of the whole Galois orbit. -/
def Inertia (N : Subgroup G) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N) (g : G) : Prop := JointFix N θ g 1

/-- A Galois triple means every ambient conjugate belongs to the actual
Galois orbit. -/
def IsGaloisTriple (N : Subgroup G) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N) : Prop := ∀ g : G, ∃ σ : Galois, JointFix N θ g σ

/-- A projective representation associated with the prescribed normal
character, on its actual inertia domain. Every factor value on that domain
is a root of unity. All multiplication and normal-equivariance laws are literal. -/
structure AssociatedProjective (N : Subgroup G) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N) where
  degree : ℕ
  positive : 0 < degree
  matrix : G → (Matrix (Fin degree) (Fin degree) cyclotomicClosure)ˣ
  factor : G → G → cyclotomicClosureˣ
  one : matrix 1 = 1
  multiplication : ∀ g h, Inertia N θ g → Inertia N θ h →
    (matrix g : Matrix (Fin degree) (Fin degree) cyclotomicClosure) *
        (matrix h : Matrix (Fin degree) (Fin degree) cyclotomicClosure) =
      (factor g h : cyclotomicClosure) •
        (matrix (g * h) : Matrix (Fin degree) (Fin degree) cyclotomicClosure)
  factor_root : ∀ g h, Inertia N θ g → Inertia N θ h →
    ∃ n : ℕ, 0 < n ∧ factor g h ^ n = 1
  affords : ∀ n : N,
    Matrix.trace (matrix n.val : Matrix (Fin degree) (Fin degree) cyclotomicClosure) =
      θ.closureCharacter n
  normal_left : ∀ g, Inertia N θ g → ∀ n : N,
    matrix (n.val * g) = matrix n.val * matrix g
  normal_right : ∀ g, Inertia N θ g → ∀ n : N,
    matrix (g * n.val) = matrix g * matrix n.val

namespace AssociatedProjective

variable {N : Subgroup G} [N.Normal] {θ : OrdinaryIrreducibleCharacter N}

/-- Coerce the actual coefficient matrix into the complex numbers. -/
def complexMatrix (P : AssociatedProjective N θ) (g : G) :
    Matrix (Fin P.degree) (Fin P.degree) ℂ :=
  (P.matrix g : Matrix _ _ cyclotomicClosure).map (algebraMap cyclotomicClosure ℂ)

/-- The actual matrix in Lemma 2.2, first conjugating its group argument,
then applying the closure automorphism coefficientwise, then including in C. -/
def twistedMatrix (P : AssociatedProjective N θ) (h g : G) (σ : Galois) :
    Matrix (Fin P.degree) (Fin P.degree) ℂ :=
  ((P.matrix (h * g * h⁻¹) : Matrix _ _ cyclotomicClosure).map σ).map
    (algebraMap cyclotomicClosure ℂ)

end AssociatedProjective

/-- The literal Definition 2.3 comparison. Here M is exactly N subgroupOf H.
The common return function on G restricts to the very same function on H;
normalization and normal-coset constancy are explicit. No desired field or
character-correspondence conclusion is a field of this structure. -/
structure GaloisDominance (N H : Subgroup G) [N.Normal]
    (θ : OrdinaryIrreducibleCharacter N)
    (φ : OrdinaryIrreducibleCharacter (N.subgroupOf H)) where
  upper_triple : IsGaloisTriple N θ
  lower_triple : IsGaloisTriple (N.subgroupOf H) φ
  product : ∀ g : G, ∃ n : N, ∃ h : H, g = n.val * h.val
  centralizer_le : Subgroup.centralizer (N : Set G) ≤ H
  stabilizers : ∀ h : H, ∀ σ : Galois,
    JointFix N θ h.val σ ↔ JointFix (N.subgroupOf H) φ h σ
  upper : AssociatedProjective N θ
  lower : AssociatedProjective (N.subgroupOf H) φ
  factor_agree : ∀ h k : H, Inertia (N.subgroupOf H) φ h →
    Inertia (N.subgroupOf H) φ k → upper.factor h.val k.val = lower.factor h k
  central_scalar : ∀ c : Subgroup.centralizer (N : Set G), ∃ z : ℂˣ,
    upper.complexMatrix c.val = (z : ℂ) • (1 : Matrix _ _ ℂ) ∧
    lower.complexMatrix ⟨c.val, centralizer_le c.property⟩ = (z : ℂ) • (1 : Matrix _ _ ℂ)
  common_return : ∀ h : H, ∀ σ : Galois, JointFix N θ h.val σ →
    ∃ μ : G → ℂˣ, μ 1 = 1 ∧
      (∀ g, Inertia N θ g → ∀ n : N, μ (g * n.val) = μ g) ∧
      ∃ T : (Matrix (Fin upper.degree) (Fin upper.degree) ℂ)ˣ,
      ∃ U : (Matrix (Fin lower.degree) (Fin lower.degree) ℂ)ˣ,
        (∀ g, Inertia N θ g →
          (T : Matrix _ _ ℂ) * upper.twistedMatrix h.val g σ =
            (μ g : ℂ) • upper.complexMatrix g * (T : Matrix _ _ ℂ)) ∧
        (∀ k : H, Inertia (N.subgroupOf H) φ k →
          (U : Matrix _ _ ℂ) * lower.twistedMatrix h k σ =
            (μ k.val : ℂ) • lower.complexMatrix k * (U : Matrix _ _ ℂ))

end Feit.BKNT
