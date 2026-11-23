import Feit.LowerCocycleLinearization

/-!
# Simultaneous ordinary extensions on the common two-cocycle cover

The first central coordinate linearizes the upper operators and the second
linearizes the lower operators. Both irreducible ordinary characters extend
the prescribed original characters through the exact normal-group equivalences.
-/

noncomputable section
namespace Feit.CommonCocycleLinearization
open CentralCocycleExtension CyclicIrreducibleExtension

variable {A Z W V U : Type*} [Group A] [CommGroup Z] [CommGroup W]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z)
  (β : NormalizedCentralCocycle (A ⧸ N) W)
  (ι : Z →* ℂˣ) (κ : W →* ℂˣ)

def upperRepresentation (P : A → (Module.End ℂ V)ˣ) (hP1 : P 1 = 1)
    (hPmul : ∀ a b, P a * P b = scalarUnit (ι (α (QuotientGroup.mk' N a)
      (QuotientGroup.mk' N b))) * P (a * b)) : Representation ℂ (Extension N (α.prod β)) V :=
  CocycleLinearization.representation N (α.prod β) (ι.comp (MonoidHom.fst Z W)) P hP1 hPmul

def lowerRepresentation (H : Subgroup A) (P : H → (Module.End ℂ U)ˣ) (hP1 : P 1 = 1)
    (hPmul : ∀ a b : H, P a * P b = scalarUnit (κ (β (QuotientGroup.mk' N (a : A))
      (QuotientGroup.mk' N (b : A)))) * P (a * b)) :
    Representation ℂ (lower N (α.prod β) H) U :=
  CocycleLinearization.lowerRepresentation N (α.prod β) H
    (κ.comp (MonoidHom.snd Z W)) P hP1 hPmul

@[simp] theorem upperRepresentation_central (P : A → (Module.End ℂ V)ˣ) (hP1 : P 1 = 1)
    (hPmul : ∀ a b, P a * P b = scalarUnit (ι (α (QuotientGroup.mk' N a)
      (QuotientGroup.mk' N b))) * P (a * b)) (z : Z) (w : W) :
    upperRepresentation N α β ι P hP1 hPmul (centralInclusion N (α.prod β) (z, w)) =
      (ι z : ℂ) • (1 : Module.End ℂ V) :=
  CocycleLinearization.representation_central N (α.prod β)
    (ι.comp (MonoidHom.fst Z W)) P hP1 hPmul (z, w)

@[simp] theorem lowerRepresentation_central (H : Subgroup A)
    (P : H → (Module.End ℂ U)ˣ) (hP1 : P 1 = 1)
    (hPmul : ∀ a b : H, P a * P b = scalarUnit (κ (β (QuotientGroup.mk' N (a : A))
      (QuotientGroup.mk' N (b : A)))) * P (a * b)) (z : Z) (w : W) :
    lowerRepresentation N α β κ H P hP1 hPmul
      (CocycleLinearization.lowerCentralInclusion N (α.prod β) H (z, w)) =
      (κ w : ℂ) • (1 : Module.End ℂ U) :=
  CocycleLinearization.lowerRepresentation_central N (α.prod β) H
    (κ.comp (MonoidHom.snd Z W)) P hP1 hPmul (z, w)

/-- Actual ordinary character extensions on the common cover. Only the genuine
projective operator laws and exact normal restrictions are premises. -/
theorem exists_extensions (H : Subgroup A) (χ : Irr N) (θ : Irr (N.subgroupOf H))
    (P : A → (Module.End ℂ (Fin χ.realization.dimension → ℂ))ˣ)
    (Q : H → (Module.End ℂ (Fin θ.realization.dimension → ℂ))ˣ)
    (hP1 : P 1 = 1) (hQ1 : Q 1 = 1)
    (hPmul : ∀ a b, P a * P b = scalarUnit (ι (α (QuotientGroup.mk' N a)
      (QuotientGroup.mk' N b))) * P (a * b))
    (hQmul : ∀ a b : H, Q a * Q b = scalarUnit (κ (β (QuotientGroup.mk' N (a : A))
      (QuotientGroup.mk' N (b : A)))) * Q (a * b))
    (hPN : ∀ n : N, P (n : A) = χ.realization.representation.asGroupHom n)
    (hQM : ∀ m : N.subgroupOf H, Q (m : H) = θ.realization.representation.asGroupHom m) :
    ∃ X : Irr (Extension N (α.prod β)), ∃ Y : Irr (lower N (α.prod β) H),
      (∀ n : normal N (α.prod β), X n.val = χ ((normalEquiv N (α.prod β)).symm n)) ∧
      (∀ m : (normal N (α.prod β)).subgroupOf (lower N (α.prod β) H),
        Y m.val = θ (intersectionEquiv N (α.prod β) H m)) := by
  letI := χ.realization.irreducible
  letI := θ.realization.irreducible
  let X := CocycleLinearization.character N (α.prod β) (ι.comp (MonoidHom.fst Z W))
    P hP1 hPmul χ.realization.representation hPN
  let Y := CocycleLinearization.lowerCharacter N (α.prod β) H (κ.comp (MonoidHom.snd Z W))
    Q hQ1 hQmul θ.realization.representation hQM
  refine ⟨X, Y, ?_, ?_⟩
  · intro n
    have he := CocycleLinearization.character_normal_subgroup N (α.prod β)
      (ι.comp (MonoidHom.fst Z W)) P hP1 hPmul χ.realization.representation hPN n
    exact he.trans (congrFun χ.realization_character _)
  · intro m
    have he := CocycleLinearization.lowerCharacter_normal_subgroup N (α.prod β) H
      (κ.comp (MonoidHom.snd Z W)) Q hQ1 hQmul θ.realization.representation hQM m
    exact he.trans (congrFun θ.realization_character _)

end Feit.CommonCocycleLinearization
