import Feit.ExceptionalFlagHeckeActionR29
import Feit.StableHeckeInvolutionInputR29
import Feit.F4SqrtTwoCyclotomicFieldR29

/-! Exact original F4 flag and Hecke source interfaces. The actual Borel,
adjacency normalization, full commutant and rational splitting are the cited
BN-pair/Harish-Chandra and Geck inputs on the same fixed-point group.
The standard interpretation fixes type F4 in characteristic two; no arbitrary
fixed-point carrier is asserted to have that interpretation. None of the
data supplies a group-character extension, inertia, or coefficient return. -/

noncomputable section
open scoped Classical TensorProduct
namespace Feit.F4OriginalPrincipalInterfacesR29
open EndomorphismFixedPeriodR11 StandardMatrixProductCornerR2

abbrev Hecke (f : ℕ) :=
  CoxeterHeckePresentationR2.Algebra ℚ CoxeterMatrix.F₄ (fun _ => (2 : ℚ) ^ f)

abbrev quadraticField := IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ)}

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]

structure FlagGeometry where
  borel : Subgroup (fixed sigma (2 * f))
  exceptional : Equiv.Perm ((fixed sigma (2 * f)) ⧸ borel)
  exceptional_mk : ∀ g : fixed sigma (2 * f), exceptional (QuotientGroup.mk g) =
    QuotientGroup.mk (automorphism sigma (2 * f) hr g)
  kernel : Fin 4 → Matrix ((fixed sigma (2 * f)) ⧸ borel)
    ((fixed sigma (2 * f)) ⧸ borel) ℚ
  normal_incidence : ∀ (g : fixed sigma (2 * f)) (i : Fin 4) x y,
    kernel i x y = kernel i (g • x) (g • y)
  exceptional_incidence : ∀ (i : Fin 4) x y,
    kernel i x y = kernel i.rev (exceptional x) (exceptional y)
  hecke : Hecke f →ₐ[ℚ] Module.End ℚ (((fixed sigma (2 * f)) ⧸ borel) → ℚ)
  generator_value : ∀ i : Fin 4,
    hecke (CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.F₄
      (fun _ => (2 : ℚ) ^ f) i) = Matrix.toLinAlgEquiv' (kernel i)

variable (D : FlagGeometry sigma f hr)

abbrev Flag := (fixed sigma (2 * f)) ⧸ D.borel

def normal : Representation ℚ (fixed sigma (2 * f)) (Flag sigma f hr D → ℚ) :=
  G2OriginalFlagOperatorsR28.normalRepresentation sigma f D.borel

def exceptionalUnit : (Module.End ℚ (Flag sigma f hr D → ℚ))ˣ :=
  G2OriginalFlagOperatorsR28.exceptionalUnit sigma f D.borel D.exceptional

def complexFlag : Representation ℂ (fixed sigma (2 * f))
    (ℂ ⊗[ℚ] (Flag sigma f hr D → ℚ)) :=
  (Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ)).toMonoidHom.comp
    (normal sigma f hr D)

def Principal (chi : Irr (fixed sigma (2 * f))) : Prop :=
  characterInnerProduct (complexFlag sigma f hr D).character
    (chi : fixed sigma (2 * f) → ℂ) ≠ 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

structure HeckeData where
  decomposition : Hecke f ≃ₐ[ℚ] MatrixProduct (K := ℚ) n
  coordinate : ∀ i, n i
  full : ℂ ⊗[ℚ] Hecke f ≃ₐ[ℂ]
    Representation.IntertwiningMap (complexFlag sigma f hr D) (complexFlag sigma f hr D)
  full_value : ∀ a : Hecke f, (full (1 ⊗ₜ[ℚ] a)).toLinearMap =
    Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ) (D.hecke a)
  diagram : Hecke f ≃ₐ[ℚ] Hecke f
  diagram_generator : ∀ i : Fin 4,
    diagram (CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.F₄
      (fun _ => (2 : ℚ) ^ f) i) =
      CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.F₄ (fun _ => (2 : ℚ) ^ f) i.rev

def StableInvolutionInput (H : HeckeData sigma f hr D n) : Prop :=
  StableHeckeInvolutionInputR29.Input quadraticField n H.decomposition H.diagram

def FixedEightInput : Prop :=
  ∃ z : fixed sigma 1, orderOf z = 8

end Feit.F4OriginalPrincipalInterfacesR29
