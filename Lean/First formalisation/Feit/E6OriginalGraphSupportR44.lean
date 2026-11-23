import Feit.E6AmbientSandwichTransportR44
import Feit.E6BorelWeightedRelationsR44

/-! The original graph supported lines on the literal K[G]e. The graph's
actual representative equality a(n)=b1*m*b2 gives the line and its explicit
scalar by weighted Borel reindexing. Normalizations are nonzero scalars from
the same original normalized Carter basis. No desired supported-line action
is an input. The original graph/representative dictionary remains explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalGraphSupportR44
open E6AmbientHeckeFieldR44 E6AmbientSandwichTransportR44 E6BorelWeightedRelationsR44

variable {K G : Type*} [Field K] [Group G] (B : Subgroup G) [Fintype B]
  (theta : B →* Kˣ)
  (a : MulAut G) (aB : MulAut B)
  (hB : ∀ b : B, a (b : G) = (aB b : G))
  (htheta : ∀ b, theta (aB b) = theta b)

def graphOperator : PrincipalSpace (K := K) (average B theta) ≃ₗ[K]
    PrincipalSpace (K := K) (average B theta) :=
  fieldOperator B a aB hB (fun b => (theta b : K))
    (fun b => congrArg (fun u : Kˣ => (u : K)) (htheta b))

def normalizedRepresentative (c : Kˣ) (n : G) :
    Module.End K (PrincipalSpace (K := K) (average B theta)) :=
  (c : K) • sandwichOperator (average B theta) (MonoidAlgebra.single n (1 : K))

theorem normalized_conjugates (n m : G) (b1 b2 : B)
    (hrepresentative : a n = (b1 : G) * m * (b2 : G)) (cn cm : Kˣ) :
    (graphOperator B theta a aB hB htheta).toLinearMap * normalizedRepresentative B theta cn n *
      (graphOperator B theta a aB hB htheta).symm.toLinearMap =
    ((cn * theta b1 * theta b2 * cm⁻¹ : Kˣ) : K) • normalizedRepresentative B theta cm m := by
  unfold normalizedRepresentative graphOperator
  rw [mul_smul_comm, smul_mul_assoc, original_representative_conjugates]
  have hs : sandwichOperator (K := K) (average B theta)
      (MonoidAlgebra.single ((b1 : G) * m * (b2 : G)) (1 : K)) =
      ((theta b1 : K) * (theta b2 : K)) •
        sandwichOperator (average B theta) (MonoidAlgebra.single m (1 : K)) :=
    sandwich_scaled (average B theta)
      (MonoidAlgebra.single ((b1 : G) * m * (b2 : G)) (1 : K))
      (MonoidAlgebra.single m (1 : K)) ((theta b1 : K) * (theta b2 : K))
      (representative_shift B theta b1 b2 m)
  rw [hrepresentative, hs, smul_smul, smul_smul]
  congr 1
  have hi : ((cm⁻¹ : Kˣ) : K) * (cm : K) = 1 :=
    congrArg (fun u : Kˣ => (u : K)) (inv_mul_cancel cm)
  simp only [Units.val_mul, mul_assoc, hi, mul_one]

/-- The actual supported line follows from the original group equality. -/
theorem exists_supported_scalar (n m : G) (b1 b2 : B)
    (hrepresentative : a n = (b1 : G) * m * (b2 : G)) (cn cm : Kˣ) :
    ∃ c : K,
      (graphOperator B theta a aB hB htheta).toLinearMap * normalizedRepresentative B theta cn n *
        (graphOperator B theta a aB hB htheta).symm.toLinearMap =
      c • normalizedRepresentative B theta cm m :=
  ⟨((cn * theta b1 * theta b2 * cm⁻¹ : Kˣ) : K),
    normalized_conjugates B theta a aB hB htheta n m b1 b2 hrepresentative cn cm⟩

end Feit.E6OriginalGraphSupportR44
