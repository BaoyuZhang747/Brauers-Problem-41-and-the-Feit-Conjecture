import Feit.OrdinaryTwistDeterminant

/-! Actual ordinary character extensions and their quotient-line action.
The carrier identifies matrix realizations by their literal trace functions.
No extension-existence or transitivity assumption is part of its definition. -/

noncomputable section
namespace Feit

variable {A : Type*} [Group A] (N : Subgroup A) [N.Normal] (θ : Irr N)

/-- Ordinary irreducible character functions whose restriction is exactly θ. -/
def CharacterExtensions := { χ : Irr A // ∀ n : N, χ (n : A) = θ n }

namespace CharacterExtensions

instance : CoeFun (CharacterExtensions N θ) (fun _ => A → ℂ) :=
  ⟨fun X => X.val⟩

@[ext] theorem ext {X Y : CharacterExtensions N θ} (h : ∀ a, X a = Y a) : X = Y :=
  Subtype.ext (Irr.ext h)

@[simp] theorem restrict (X : CharacterExtensions N θ) (n : N) : X (n : A) = θ n :=
  X.property n

/-- Twist by the actual inflation of a quotient linear character. -/
def twist (ℓ : A ⧸ N →* ℂˣ) (X : CharacterExtensions N θ) : CharacterExtensions N θ :=
  ⟨X.val.twist (ℓ.comp (QuotientGroup.mk' N)), fun n => by
    rw [Irr.twist_apply]
    have hn : QuotientGroup.mk' N (n : A) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
    simp only [MonoidHom.comp_apply, hn, map_one, Units.val_one, one_mul]
    exact X.property n⟩

@[simp] theorem twist_apply (ℓ : A ⧸ N →* ℂˣ) (X : CharacterExtensions N θ) (a : A) :
    twist N θ ℓ X a = (ℓ (QuotientGroup.mk' N a) : ℂ) * X a :=
  Irr.twist_apply _ _ _

instance : MulAction (A ⧸ N →* ℂˣ) (CharacterExtensions N θ) where
  smul := twist N θ
  one_smul X := by
    apply ext N θ
    intro a
    change twist N θ 1 X a = X a
    rw [twist_apply]
    simp
  mul_smul ℓ t X := by
    apply ext N θ
    intro a
    change twist N θ (ℓ * t) X a = twist N θ ℓ (twist N θ t X) a
    simp only [twist_apply, MonoidHom.mul_apply, Units.val_mul, mul_assoc]

@[simp] theorem smul_apply (ℓ : A ⧸ N →* ℂˣ) (X : CharacterExtensions N θ) (a : A) :
    (ℓ • X) a = (ℓ (QuotientGroup.mk' N a) : ℂ) * X a := twist_apply N θ ℓ X a

end CharacterExtensions
end Feit
