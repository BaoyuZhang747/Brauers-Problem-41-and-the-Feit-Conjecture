import Feit.G2QuadraticBorelFullOuterR30
import Feit.MultiplicityOneMackeyR6

/-! The actual full-outer Borel induction used by the order-two G2 argument.
The inducing subgroup is the literal range in the original ambient group.
Its normal intersection is identified with the original Borel, and rational
trace and product Mackey restriction are derived from the constructed line. -/
noncomputable section
namespace Feit.G2QuadraticBorelInductionR31
open CyclicAutomorphismAmbient G2QuadraticBorelFullOuterR30

variable {S : Type*} [Group S] (phi : MulAut S) (B : Subgroup S)
  (rho : Subgroup.zpowers phi →* MulAut B)
  (hcov : ∀ e b, (rho e b : S) = e.val (b : S))

def inducingSubgroup : Subgroup (Ambient phi) := (inclusion phi B rho hcov).range

def rangeEquiv : B ⋊[rho] Subgroup.zpowers phi ≃* inducingSubgroup phi B rho hcov :=
  MonoidHom.ofInjective (inclusion_injective phi B rho hcov)

theorem rangeEquiv_val (x : B ⋊[rho] Subgroup.zpowers phi) :
    (rangeEquiv phi B rho hcov x : Ambient phi) = inclusion phi B rho hcov x := rfl

def normalIntersectionEquiv :
    B ≃* (inducingSubgroup phi B rho hcov).subgroupOf (normal phi) where
  toFun b := ⟨normalEquiv phi (b : S), ⟨SemidirectProduct.inl b, rfl⟩⟩
  invFun x := ⟨x.val.val.left, (inclusion_range phi B rho hcov x.val.val).mp x.property⟩
  left_inv b := rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact x.val.property.symm
  map_mul' b c := by
    apply Subtype.ext
    exact (normalEquiv phi).map_mul (b : S) (c : S)

theorem normalIntersectionEquiv_val (b : B) :
    (((normalIntersectionEquiv phi B rho hcov b : normal phi) : Ambient phi)) =
      SemidirectProduct.inl (b : S) := rfl

variable (theta : B →* ℂˣ)
  (hgenerator : ∀ b, theta (rho (generatorAut phi) b) = theta b)

def rangeCharacter : inducingSubgroup phi B rho hcov →* ℂˣ :=
  (extension phi B rho theta hgenerator).comp
    (rangeEquiv phi B rho hcov).symm.toMonoidHom

theorem rangeCharacter_equiv (x : B ⋊[rho] Subgroup.zpowers phi) :
    rangeCharacter phi B rho hcov theta hgenerator (rangeEquiv phi B rho hcov x) =
      extension phi B rho theta hgenerator x := by
  change extension phi B rho theta hgenerator
    ((rangeEquiv phi B rho hcov).symm (rangeEquiv phi B rho hcov x)) = _
  rw [MulEquiv.symm_apply_apply]

theorem intersection_character (b : B) :
    rangeCharacter phi B rho hcov theta hgenerator
      ⟨((normalIntersectionEquiv phi B rho hcov b : normal phi) : Ambient phi),
        (normalIntersectionEquiv phi B rho hcov b).property⟩ = theta b := by
  exact rangeCharacter_equiv phi B rho hcov theta hgenerator (SemidirectProduct.inl b)

theorem rangeCharacter_rational (hsq : ∀ b, theta b ^ 2 = 1)
    (x : inducingSubgroup phi B rho hcov) :
    ∃ c : ℚ, (rangeCharacter phi B rho hcov theta hgenerator x : ℂ) = (c : ℂ) :=
  extension_rational phi B rho theta hgenerator hsq ((rangeEquiv phi B rho hcov).symm x)

theorem factor (x : Ambient phi) :
    ∃ n : normal phi, ∃ q : inducingSubgroup phi B rho hcov,
      x = (n : Ambient phi) * (q : Ambient phi) := by
  refine ⟨normalEquiv phi x.left, rangeEquiv phi B rho hcov (SemidirectProduct.inr x.right), ?_⟩
  exact (SemidirectProduct.inl_left_mul_inr_right x).symm

abbrev Space := Representation.coindV (inducingSubgroup phi B rho hcov).subtype
  (linearCharacterRepresentation (rangeCharacter phi B rho hcov theta hgenerator))

def induced [Fintype (Ambient phi)] : Representation ℂ (Ambient phi)
    (Space phi B rho hcov theta hgenerator) :=
  finiteInducedRepresentation (inducingSubgroup phi B rho hcov)
    (linearCharacterRepresentation (rangeCharacter phi B rho hcov theta hgenerator))

theorem induced_character [Fintype (Ambient phi)] :
    (induced phi B rho hcov theta hgenerator).character =
      inducedCharacterFunction (inducingSubgroup phi B rho hcov)
        (fun x => (rangeCharacter phi B rho hcov theta hgenerator x : ℂ)) := by
  unfold induced
  rw [finiteInducedRepresentation_character]
  congr 1
  funext x
  exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x

theorem induced_rational [Fintype (Ambient phi)] (hsq : ∀ b, theta b ^ 2 = 1)
    (x : Ambient phi) :
    ∃ c : ℚ, (induced phi B rho hcov theta hgenerator).character x = (c : ℂ) := by
  have hfield : characterField
      (fun q => (rangeCharacter phi B rho hcov theta hgenerator q : ℂ)) ≤ ⊥ := by
    apply characterField_le_iff.mpr
    intro q
    obtain ⟨c, hc⟩ := rangeCharacter_rational phi B rho hcov theta hgenerator hsq q
    rw [hc]
    exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem c
  rw [induced_character]
  have hx := hfield (inducedCharacterFunction_mem_characterField
    (inducingSubgroup phi B rho hcov)
    (fun q => (rangeCharacter phi B rho hcov theta hgenerator q : ℂ)) x)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hx
  exact ⟨c, by simpa using hc.symm⟩

theorem normal_character [Fintype (Ambient phi)] (n : normal phi) :
    (induced phi B rho hcov theta hgenerator).character (n : Ambient phi) =
      inducedCharacterFunction ((inducingSubgroup phi B rho hcov).subgroupOf (normal phi))
        (fun c => (rangeCharacter phi B rho hcov theta hgenerator
          ⟨((c : normal phi) : Ambient phi), c.property⟩ : ℂ)) n := by
  rw [induced_character]
  have hline : (OrdinaryIrreducibleCharacter.ofLinearCharacter
      (rangeCharacter phi B rho hcov theta hgenerator)).character =
      fun x => (rangeCharacter phi B rho hcov theta hgenerator x : ℂ) := by
    funext x
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x
  simpa only [hline] using
    MultiplicityOneMackeyR6.restrict_induced
      (inducingSubgroup phi B rho hcov) (normal phi) (factor phi B rho hcov)
      (OrdinaryIrreducibleCharacter.ofLinearCharacter
        (rangeCharacter phi B rho hcov theta hgenerator)) n

end Feit.G2QuadraticBorelInductionR31
