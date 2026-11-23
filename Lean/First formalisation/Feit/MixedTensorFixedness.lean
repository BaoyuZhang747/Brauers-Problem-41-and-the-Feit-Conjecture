import Feit.MatchedTensorCompositum
import Feit.ProjectiveDomainTwists
import Feit.CharacterTransport
import Feit.CommonLiftConjugationPair

/-!
# Mixed coefficient and domain fixedness of tensor characters

This proves the matrix-algebra step in `red:mixed-fixedness`. Coefficients
are changed in K before inclusion in ℂ. The domain change is an actual group
automorphism, and its corrected tensor is the pullback of the original
representation. The later assertion about induced characters is separate.
-/

namespace Feit.MixedTensorFixedness

open Feit.ProjectiveCochains Feit.ProjectiveIntertwiners Feit.ProjectiveTensor
open Feit.ProjectiveTensorEquivalence Feit.ProjectiveDomainTwists
open Feit.MatchedTensorFixedness Feit.MatchedTensorCompositum
open scoped Kronecker

variable {K L : Type*} [Field K] [Field L]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The actual unit matrices `e B^a`. The scalar need not be a character. -/
def domainTwistedUnits {G : Type*} (a : G → G) (e : G → Kˣ)
    (B : G → (Matrix κ κ K)ˣ) (g : G) : (Matrix κ κ K)ˣ :=
  scalarMatrixUnit (e g) * B (a g)

@[simp] theorem coe_domainTwistedUnits {G : Type*} (a : G → G) (e : G → Kˣ)
    (B : G → (Matrix κ κ K)ˣ) (g : G) :
    (domainTwistedUnits a e B g : Matrix κ κ K) = (e g : K) • (B (a g) : Matrix κ κ K) := by
  simp only [domainTwistedUnits, Units.val_mul, coe_scalarMatrixUnit,
    Matrix.smul_mul, Matrix.one_mul]

/-- The literal domain return forces the inverse factor of `e B^a`. -/
theorem domainTwistedUnits_factor {G : Type*} [Monoid G] [Nonempty ι]
    (a : G →* G) (f : G → G → Kˣ) (e : G → Kˣ)
    (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (ha : ∀ g, (P (a g) : Matrix ι ι K) = (e g : K) • (P g : Matrix ι ι K))
    (B : G → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K))) :
    HasMatrixFactor (fun g h => (f g h)⁻¹)
      (fun g => (domainTwistedUnits a e B g : Matrix κ κ K)) := by
  intro g h
  simpa only [coe_domainTwistedUnits, cochainTwist] using
    inverse_factor_domain_return a f e P hP ha (fun g => (B g : Matrix κ κ K)) hB g h

/-- Moving the scalar from P to B gives exactly the original tensor evaluated
at the domain homomorphism, at the level of operators, not only traces. -/
theorem domain_tensor_eq_comp {G : Type*} [Monoid G] [Nonempty ι]
    (c : K →+* L) (a : G →* G) (f : G → G → Kˣ) (e : G → Kˣ)
    (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (ha : ∀ g, (P (a g) : Matrix ι ι K) = (e g : K) • (P g : Matrix ι ι K))
    (B : G → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K))) :
    mappedTensorRepresentation c f P (domainTwistedUnits a e B) hP
      (domainTwistedUnits_factor a f e P hP ha B hB) =
      (mappedTensorRepresentation c f P B hP hB).comp a := by
  apply MonoidHom.ext
  intro g
  change Matrix.toLin' ((P g : Matrix ι ι K).map c ⊗ₖ
    (domainTwistedUnits a e B g : Matrix κ κ K).map c) =
    Matrix.toLin' ((P (a g) : Matrix ι ι K).map c ⊗ₖ (B (a g) : Matrix κ κ K).map c)
  rw [coe_domainTwistedUnits, ha,
    Matrix.map_smul' c _ _ (map_mul c), Matrix.map_smul' c _ _ (map_mul c)]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem domain_tensor_character {G : Type*} [Monoid G] [Nonempty ι]
    (c : K →+* L) (a : G →* G) (f : G → G → Kˣ) (e : G → Kˣ)
    (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (ha : ∀ g, (P (a g) : Matrix ι ι K) = (e g : K) • (P g : Matrix ι ι K))
    (B : G → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K))) (g : G) :
    (mappedTensorRepresentation c f P (domainTwistedUnits a e B) hP
      (domainTwistedUnits_factor a f e P hP ha B hB)).character g =
      c (Matrix.trace (P (a g) : Matrix ι ι K) * Matrix.trace (B (a g) : Matrix κ κ K)) := by
  rw [domain_tensor_eq_comp c a f e P hP ha B hB]
  exact mappedTensorRepresentation_character c f P B hP hB (a g)

/-- Irreducibility of the corrected domain tensor follows from the original
tensor, because the domain change is surjective. -/
theorem domain_tensor_irreducible {G : Type*} [Monoid G] [Nonempty ι]
    (c : K →+* L) (a : G →* G) (hasurj : Function.Surjective a)
    (f : G → G → Kˣ) (e : G → Kˣ) (P : G → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (ha : ∀ g, (P (a g) : Matrix ι ι K) = (e g : K) • (P g : Matrix ι ι K))
    (B : G → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K)))
    [Representation.IsIrreducible (mappedTensorRepresentation c f P B hP hB)] :
    Representation.IsIrreducible (mappedTensorRepresentation c f P (domainTwistedUnits a e B) hP
      (domainTwistedUnits_factor a f e P hP ha B hB)) := by
  rw [domain_tensor_eq_comp c a f e P hP ha B hB]
  exact (Feit.isIrreducible_comp_iff_of_surjective _ a hasurj).mpr inferInstance

/-- Mixed coefficient/domain equality of the actual tensor trace is equivalent
to equivalence of `b B^σ` and `e B^a`. No transformed irreducibility, character
parametrisation injectivity, or automorphism of ℂ is an input. -/
theorem mixed_trace_iff_multiplicity_equiv
    {G N : Type*} [Group G] [Finite G] [Monoid N] [Nonempty ι]
    (c : K →+* ℂ) (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (j : N →* G) (a : MulAut G) (haN : ∀ n, a (j n) = j n)
    (f : G → G → Kˣ) (b e : G → Kˣ) (σ : K ≃+* K)
    (P : G → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun g => (P g : Matrix ι ι K)))
    (hT : HasCoefficientReturn σ b P T)
    (ha : ∀ g, (P (a g) : Matrix ι ι K) = (e g : K) • (P g : Matrix ι ι K))
    (B : G → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun g h => (f g h)⁻¹) (fun g => (B g : Matrix κ κ K)))
    (hPN : ∀ n, (matrixUnitMap c (P (j n)) : Matrix ι ι ℂ) =
      LinearMap.toMatrixAlgEquiv' (ρ n))
    (hBN : ∀ n, B (j n) = 1) (hbN : ∀ n, b (j n) = 1) (heN : ∀ n, e (j n) = 1)
    [Representation.IsIrreducible (mappedTensorRepresentation c f P B hP hB)] :
    (∀ g, σ (Matrix.trace (P g : Matrix ι ι K) * Matrix.trace (B g : Matrix κ κ K)) =
      Matrix.trace (P (a g) : Matrix ι ι K) * Matrix.trace (B (a g) : Matrix κ κ K)) ↔
    ∃ u : (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ), ∀ g,
      u.toLinearMap.comp (Matrix.toLin' (matrixUnitMap c (twistedUnits σ b B g) : Matrix κ κ ℂ)) =
      (Matrix.toLin' (matrixUnitMap c (domainTwistedUnits a e B g) : Matrix κ κ ℂ)).comp
        u.toLinearMap := by
  let C := twistedUnits σ b B
  let D := domainTwistedUnits a e B
  have hC := twistedUnits_factor f b σ P T hP hT B hB
  have hD := domainTwistedUnits_factor a.toMonoidHom f e P hP ha B hB
  have hCN : ∀ n, C (j n) = 1 := by
    intro n
    simp [C, twistedUnits, hbN n, hBN n, scalarMatrixUnit]
  have hDN : ∀ n, D (j n) = 1 := by
    intro n
    simp [D, domainTwistedUnits, heN n, haN n, hBN n, scalarMatrixUnit]
  let : Representation.IsIrreducible (mappedTensorRepresentation c f P D hP hD) :=
    domain_tensor_irreducible c a.toMonoidHom a.surjective f e P hP ha B hB
  constructor
  · intro hmix
    have hchar : (mappedTensorRepresentation c f P D hP hD).character =
        (mappedTensorRepresentation c f P C hP hC).character := by
      funext g
      exact (domain_tensor_character c a.toMonoidHom f e P hP ha B hB g).trans
        ((congrArg c (hmix g)).symm.trans
          (twisted_tensor_character c f b σ P T hP hT B hB g).symm)
    obtain ⟨v⟩ := Feit.nonempty_representationEquiv_of_character_eq_of_irreducible_left
      (mappedTensorRepresentation c f P D hP hD) (mappedTensorRepresentation c f P C hP hC) hchar
    exact multiplicity_equiv_of_tensor_representationEquiv ρ j
      (fun g h => unitMap c (f g h)) (fun g => matrixUnitMap c (P g))
      (fun g => matrixUnitMap c (C g)) (fun g => matrixUnitMap c (D g))
      (matrixFactor_map c f (fun g => (P g : Matrix ι ι K)) hP)
      (inverse_matrixFactor_map c f C hC) (inverse_matrixFactor_map c f D hD)
      hPN (by intro n; simp only [hCN n, map_one, Units.val_one])
      (by intro n; simp only [hDN n, map_one, Units.val_one]) v.symm
  · rintro ⟨u, hu⟩ g
    have ht := trace_eq_of_linear_intertwiner
      (matrixUnitMap c (C g) : Matrix κ κ ℂ)
      (matrixUnitMap c (D g) : Matrix κ κ ℂ) u (hu g)
    apply c.injective
    calc
      c (σ (Matrix.trace (P g : Matrix ι ι K) * Matrix.trace (B g : Matrix κ κ K))) =
          (mappedTensorRepresentation c f P C hP hC).character g :=
        (twisted_tensor_character c f b σ P T hP hT B hB g).symm
      _ = (mappedTensorRepresentation c f P D hP hD).character g := by
        change LinearMap.trace ℂ _ (Matrix.toLin'
          ((matrixUnitMap c (P g) : Matrix ι ι ℂ) ⊗ₖ (matrixUnitMap c (C g) : Matrix κ κ ℂ))) =
          LinearMap.trace ℂ _ (Matrix.toLin'
          ((matrixUnitMap c (P g) : Matrix ι ι ℂ) ⊗ₖ (matrixUnitMap c (D g) : Matrix κ κ ℂ)))
        rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq,
          Matrix.trace_kronecker, Matrix.trace_kronecker, ht]
      _ = _ := domain_tensor_character c a.toMonoidHom f e P hP ha B hB g

section Quotient

variable {Q G H N M ν : Type*} [Group Q] [Group G] [Finite G] [Group H] [Finite H]
  [Monoid N] [Monoid M] [Fintype ν] [DecidableEq ν]
variable {c : K →+* ℂ} {f : Q → Q → Kˣ} {B : Q → (Matrix κ κ K)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K))}

/-- Both kinds of corrected multiplicities descend to the same quotient. -/
theorem mixedness_iff_quotient_equiv [Nonempty ι]
    (S : QuotientTensorSystem c f B hB G N ι) (hB1 : B 1 = 1)
    (σ : K ≃+* K) (b e : Q → Kˣ) (hb1 : b 1 = 1) (he1 : e 1 = 1)
    (a : MulAut G) (aq : Q →* Q)
    (hqa : ∀ g, S.quotient (a g) = aq (S.quotient g))
    (haN : ∀ n, a (S.normalEmbedding n) = S.normalEmbedding n)
    (T : (Matrix ι ι K)ˣ)
    (hT : HasCoefficientReturn σ (fun g => b (S.quotient g)) S.projective T)
    (ha : ∀ g, (S.projective (a g) : Matrix ι ι K) =
      (e (S.quotient g) : K) • (S.projective g : Matrix ι ι K)) :
    (∀ g, σ (S.tensorTrace g) = S.tensorTrace (a g)) ↔
    ∃ u : (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ), ∀ q,
      u.toLinearMap.comp (Matrix.toLin' (matrixUnitMap c (twistedUnits σ b B q) : Matrix κ κ ℂ)) =
      (Matrix.toLin' (matrixUnitMap c (domainTwistedUnits aq e B q) : Matrix κ κ ℂ)).comp
        u.toLinearMap := by
  let : Representation.IsIrreducible S.normalRepresentation := S.normal_irreducible
  let : Representation.IsIrreducible
      (mappedTensorRepresentation c (fun g h => f (S.quotient g) (S.quotient h)) S.projective
        (fun g => B (S.quotient g)) S.factor
        (matrixFactor_comap S.quotient (fun q r => (f q r)⁻¹)
          (fun q => (B q : Matrix κ κ K)) hB)) := S.tensor_irreducible
  have hi := mixed_trace_iff_multiplicity_equiv c S.normalRepresentation S.normalEmbedding a haN
    (fun g h => f (S.quotient g) (S.quotient h))
    (fun g => b (S.quotient g)) (fun g => e (S.quotient g)) σ S.projective T S.factor hT ha
    (fun g => B (S.quotient g))
    (matrixFactor_comap S.quotient (fun q r => (f q r)⁻¹)
      (fun q => (B q : Matrix κ κ K)) hB) S.normal_restriction
    (by intro n; rw [S.quotient_normal, hB1])
    (by intro n; rw [S.quotient_normal, hb1])
    (by intro n; rw [S.quotient_normal, he1])
  have hd : domainTwistedUnits a (fun g => e (S.quotient g)) (fun g => B (S.quotient g)) =
      fun g => domainTwistedUnits aq e B (S.quotient g) := by
    funext g
    simp only [domainTwistedUnits, hqa]
  rw [hd] at hi
  exact hi.trans (multiplicity_equiv_comap_iff c S.quotient S.quotient_surjective
    (twistedUnits σ b B) (domainTwistedUnits aq e B))

/-- Literal simultaneous domain returns, with one actual quotient action and
one cochain. This records matrix equations, not mixed character fixedness. -/
structure PairedDomainReturn (S : QuotientTensorSystem c f B hB G N ι)
    (T : QuotientTensorSystem c f B hB H M ν) where
  quotientAction : Q →* Q
  cochain : Q → Kˣ
  cochain_one : cochain 1 = 1
  upperDomain : MulAut G
  lowerDomain : MulAut H
  upper_quotient : ∀ g, S.quotient (upperDomain g) = quotientAction (S.quotient g)
  lower_quotient : ∀ h, T.quotient (lowerDomain h) = quotientAction (T.quotient h)
  upper_normal : ∀ n, upperDomain (S.normalEmbedding n) = S.normalEmbedding n
  lower_normal : ∀ m, lowerDomain (T.normalEmbedding m) = T.normalEmbedding m
  upper_return : ∀ g, (S.projective (upperDomain g) : Matrix ι ι K) =
    (cochain (S.quotient g) : K) • (S.projective g : Matrix ι ι K)
  lower_return : ∀ h, (T.projective (lowerDomain h) : Matrix ν ν K) =
    (cochain (T.quotient h) : K) • (T.projective h : Matrix ν ν K)

/-- The mixed equivalence in `red:mixed-fixedness`, derived by comparing both
sides with the same two inverse-factor systems on the common quotient. -/
theorem paired_mixedness [Nonempty ι] [Nonempty ν]
    (S : QuotientTensorSystem c f B hB G N ι) (T : QuotientTensorSystem c f B hB H M ν)
    (hB1 : B 1 = 1) (σ : K ≃+* K) (R : PairedReturn S T σ) (D : PairedDomainReturn S T) :
    (∀ g, σ (S.tensorTrace g) = S.tensorTrace (D.upperDomain g)) ↔
      ∀ h, σ (T.tensorTrace h) = T.tensorTrace (D.lowerDomain h) :=
  (mixedness_iff_quotient_equiv S hB1 σ R.cochain D.cochain R.cochain_one D.cochain_one
    D.upperDomain D.quotientAction D.upper_quotient D.upper_normal
    R.upperConjugator R.upper_return D.upper_return).trans
    (mixedness_iff_quotient_equiv T hB1 σ R.cochain D.cochain R.cochain_one D.cochain_one
      D.lowerDomain D.quotientAction D.lower_quotient D.lower_normal
      R.lowerConjugator R.lower_return D.lower_return).symm

end Quotient

section CommonLift

open Feit.CommonLift Feit.AssociatedProjective

variable {V Ω N₀ M₀ ν : Type*} [Group V] [Finite V] [Group Ω]
  [Monoid N₀] [Monoid M₀] [Fintype ν] [DecidableEq ν] [Nonempty ι]
  {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}

/-- The literal common-lift construction supplies the paired domain returns.
The quotient action and cochain are constructed here. The normal-image and
matrix identifications are adapter facts, not character fixedness assumptions.
In particular, the upper and lower scalar equations are proved by the common
lift displacement, using the same scalar character on the action kernel. -/
noncomputable def pairedDomainReturnOfCommonLift
    (D : Data N U H) (R : ScalarRepresentation (K := K) (ι := ι) D)
    (L : LowerScalarRepresentation (κ := ν) D R)
    (c : K →+* ℂ) (f : V ⧸ N → V ⧸ N → Kˣ)
    (B : V ⧸ N → (Matrix κ κ K)ˣ)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K)))
    (S : QuotientTensorSystem c f B hB V N₀ ι)
    (T : QuotientTensorSystem c f B hB U M₀ ν)
    (hSQ : S.quotient = QuotientGroup.mk' N)
    (hTQ : T.quotient = (QuotientGroup.mk' N).comp U.subtype)
    (hSP : S.projective = R.projective D) (hTP : T.projective = L.projective D R)
    (hSN : ∀ n, S.normalEmbedding n ∈ N)
    (hTN : ∀ m, (T.normalEmbedding m : V) ∈ N)
    (a : MulAut V) (ha : ∀ v, D.actionV (a v) = D.actionV v)
    (haN : ∀ n : N, a (n : V) = (n : V))
    (aU : MulAut U) (compatible : ∀ u : U, (aU u : V) = a (u : V)) :
    PairedDomainReturn S T where
  quotientAction := QuotientGroup.map N N a.toMonoidHom (by
    intro v hv
    change a v ∈ N
    rw [haN ⟨v, hv⟩]
    exact hv)
  cochain := CommonLiftConjugation.cochain D R a ha
  cochain_one := CommonLiftConjugation.cochain_one D R a ha
  upperDomain := a
  lowerDomain := aU
  upper_quotient := by
    intro v
    rw [hSQ]
    rfl
  lower_quotient := by
    intro u
    rw [hTQ]
    change QuotientGroup.mk' N (aU u : V) = QuotientGroup.mk' N (a (u : V))
    rw [compatible]
  upper_normal := by
    intro n
    exact haN ⟨S.normalEmbedding n, hSN n⟩
  lower_normal := by
    intro m
    apply Subtype.ext
    rw [compatible]
    exact haN ⟨(T.normalEmbedding m : V), hTN m⟩
  upper_return := by
    intro v
    rw [hSP, hSQ]
    exact CommonLiftConjugation.projective_conjugation D R a ha haN v
  lower_return := by
    intro u
    rw [hTP, hTQ]
    exact CommonLiftConjugation.lower_projective_conjugation D R L a ha haN aU compatible u

end CommonLift

end Feit.MixedTensorFixedness
