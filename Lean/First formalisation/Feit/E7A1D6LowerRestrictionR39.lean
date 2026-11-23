import Feit.CyclicLiftLeviInflationExplicitR25
import Feit.MatchedTensorNormal

/-! The same parabolic inflation restricted to the smaller normal subgroup.
The restricted projection, its surjectivity, and the irreducible lower field
are derived. The chosen cyclic Levi extension is not assumed rational. -/
noncomputable section
namespace Feit.E7A1D6LowerRestrictionR39
open Representation
open CyclicAutomorphismAmbient (Ambient normal)
open CyclicLiftGeometryR14 (lower lowerEquiv)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G : Type*} [Group G] [Fintype G]
  (P L U S : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (hUS : U ≤ S)

include hUS in
private theorem projection_mem (p : (S ⊓ P : Subgroup G)) :
    (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor
      (Subgroup.inclusion inf_le_right p) : G) ∈ S := by
  obtain ⟨l, u, hlu⟩ := hfactor (Subgroup.inclusion inf_le_right p)
  rw [ParabolicLeviProjectionR13.projection_of_factor P L U hLP hUP hdis hfactor
    (Subgroup.inclusion inf_le_right p) l u hlu]
  have hl : (l : G) = (p : G) * (u : G)⁻¹ := by
    change (p : G) = (l : G) * (u : G) at hlu
    rw [hlu]
    simp only [mul_inv_cancel_right]
  rw [hl]
  exact S.mul_mem p.property.1 (S.inv_mem (hUS u.property))

/-- The literal Levi projection restricted to the smaller normal subgroup. -/
def restrictedProjection : (S ⊓ P : Subgroup G) →* (L ⊓ S : Subgroup G) where
  toFun p := ⟨ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor
    (Subgroup.inclusion inf_le_right p),
    ⟨(ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor
      (Subgroup.inclusion inf_le_right p)).property,
      projection_mem P L U S hLP hUP hdis hfactor hUS p⟩⟩
  map_one' := Subtype.ext (congrArg (fun l : L => (l : G))
    (map_one (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor)))
  map_mul' p q := Subtype.ext (congrArg (fun l : L => (l : G))
    (map_mul (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor)
      (Subgroup.inclusion inf_le_right p) (Subgroup.inclusion inf_le_right q)))

/-- Levi inclusion is a right inverse; no surjectivity premise is supplied. -/
theorem restrictedProjection_surjective :
    Function.Surjective (restrictedProjection P L U S hLP hUP hdis hfactor hUS) := by
  intro l
  refine ⟨⟨(l : G), l.property.2, hLP l.property.1⟩, ?_⟩
  apply Subtype.ext
  change (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor
    (Subgroup.inclusion hLP (⟨(l : G), l.property.1⟩ : L)) : G) = (l : G)
  rw [ParabolicLeviProjectionR13.projection_levi]

variable (phi : MulAut G) (hP : P.map phi.toMonoidHom = P)

include hP in
/-- The actual smaller intersection is the inl image of S intersect P. -/
theorem carrier_intersection :
    lower phi S ⊓ carrier phi P 1 = lower phi (S ⊓ P) := by
  have hPN := CyclicLiftQuotientR14.intersection phi P 1 hP
    (Subgroup.one_mem _) (orderOf phi) rfl (map_one phi)
    (by simpa only [one_pow] using P.one_mem)
  have he : lower phi S ⊓ carrier phi P 1 =
      lower phi S ⊓ (carrier phi P 1 ⊓ normal phi) := by
    apply le_antisymm
    · exact le_inf inf_le_left
        (le_inf inf_le_right (inf_le_left.trans (CyclicLiftGeometryR14.lower_le_normal phi S)))
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
  rw [he, hPN]
  exact (Subgroup.map_inf S P SemidirectProduct.inl SemidirectProduct.inl_injective).symm

/-- The same inl coordinates, with no replacement parabolic. -/
def intersectionEquiv :
    (lower phi S ⊓ carrier phi P 1 : Subgroup (Ambient phi)) ≃* (S ⊓ P : Subgroup G) :=
  (MulEquiv.subgroupCongr (carrier_intersection P S phi hP)).trans
    (lowerEquiv phi (S ⊓ P)).symm

theorem intersectionEquiv_value (x : (lower phi S ⊓ carrier phi P 1 : Subgroup (Ambient phi))) :
    (SemidirectProduct.inl ((intersectionEquiv P S phi hP x : (S ⊓ P : Subgroup G)) : G) :
      Ambient phi) = (x : Ambient phi) := by
  change ((lowerEquiv phi (S ⊓ P)) (intersectionEquiv P S phi hP x) : Ambient phi) = _
  exact congrArg (fun y : lower phi (S ⊓ P) => (y : Ambient phi))
    ((lowerEquiv phi (S ⊓ P)).apply_symm_apply _)

/-- The original parabolic projection on the literal smaller intersection. -/
def normalProjection :
    (lower phi S ⊓ carrier phi P 1 : Subgroup (Ambient phi)) →* (L ⊓ S : Subgroup G) :=
  (restrictedProjection P L U S hLP hUP hdis hfactor hUS).comp
    (intersectionEquiv P S phi hP).toMonoidHom

theorem normalProjection_surjective :
    Function.Surjective (normalProjection P L U S hLP hUP hdis hfactor hUS phi hP) :=
  (restrictedProjection_surjective P L U S hLP hUP hdis hfactor hUS).comp
    (intersectionEquiv P S phi hP).surjective

variable {d : ℕ} (rho : Representation ℂ L (Fin d → ℂ))
  (hirr : IsIrreducible (rho.comp (Subgroup.inclusion (inf_le_left : L ⊓ S ≤ L))))

/-- The prescribed restricted Levi source pulled back along the derived map. -/
def lowerCharacter : OrdinaryIrreducibleCharacter (lower phi S ⊓ carrier phi P 1 : Subgroup (Ambient phi)) :=
  ({ dimension := d,
     representation := rho.comp (Subgroup.inclusion (inf_le_left : L ⊓ S ≤ L)),
     irreducible := hirr } : OrdinaryIrreducibleCharacter (L ⊓ S : Subgroup G)).pullback
    (normalProjection P L U S hLP hUP hdis hfactor hUS phi hP)
    (normalProjection_surjective P L U S hLP hUP hdis hfactor hUS phi hP)

theorem lowerCharacter_field :
    (lowerCharacter P L U S hLP hUP hdis hfactor hUS phi hP rho hirr).field =
      characterField (Representation.character (rho.comp (Subgroup.inclusion (inf_le_left : L ⊓ S ≤ L)))) :=
  OrdinaryIrreducibleCharacter.pullback_field _ _ _

/-- Restriction of the SAME nonlinear Y has the prescribed source character. -/
theorem lower_character (Y : Irr (carrier phi P 1))
    (hY : ∀ p : P, Y (lowerHom phi P 1 p) =
      rho.character (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor p)) :
    (Representation.character (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : lower phi S ⊓ carrier phi P 1 ≤ carrier phi P 1)))) =
      (lowerCharacter P L U S hLP hUP hdis hfactor hUS phi hP rho hirr).character := by
  funext x
  let p : P := Subgroup.inclusion inf_le_right (intersectionEquiv P S phi hP x)
  have hx : lowerHom phi P 1 p = Subgroup.inclusion inf_le_right x :=
    Subtype.ext (intersectionEquiv_value P S phi hP x)
  change Y.realization.character (Subgroup.inclusion inf_le_right x) = _
  rw [Irr.realization_character, ← hx]
  exact hY p

include hUS hP hirr in
/-- Actual restriction irreducibility and its exact value field, including Q. -/
theorem lower_restriction (Y : Irr (carrier phi P 1))
    (hY : ∀ p : P, Y (lowerHom phi P 1 p) =
      rho.character (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor p)) :
    IsIrreducible (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : lower phi S ⊓ carrier phi P 1 ≤ carrier phi P 1))) ∧
    characterField (Representation.character (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : lower phi S ⊓ carrier phi P 1 ≤ carrier phi P 1)))) =
      characterField (Representation.character (rho.comp (Subgroup.inclusion (inf_le_left : L ⊓ S ≤ L)))) := by
  let beta := lowerCharacter P L U S hLP hUP hdis hfactor hUS phi hP rho hirr
  have hchar := lower_character P L U S hLP hUP hdis hfactor hUS phi hP rho hirr Y hY
  letI : IsIrreducible beta.representation := beta.irreducible
  refine ⟨MatchedTensorNormal.isIrreducible_of_character_eq beta.representation _ hchar.symm, ?_⟩
  exact (congrArg characterField hchar).trans
    (lowerCharacter_field P L U S hLP hUP hdis hfactor hUS phi hP rho hirr)

/-- The diagonal supplement and field generator give the full ambient group. -/
theorem ambient_supplement (hSP : S ⊔ P = ⊤) :
    lower phi S ⊔ carrier phi P 1 = ⊤ := by
  have hn : normal phi ≤ lower phi S ⊔ lower phi P := by
    intro x hx
    have he : (SemidirectProduct.inl x.left : Ambient phi) = x := by
      apply SemidirectProduct.ext
      · rfl
      · exact hx.symm
    have hm : x ∈ (S ⊔ P).map (SemidirectProduct.inl : G →* Ambient phi) :=
      ⟨x.left, by rw [hSP]; trivial, he⟩
    simpa only [Subgroup.map_sup, CyclicLiftGeometryR14.lower] using hm
  apply top_unique
  rw [← CyclicLiftQuotientR14.ambient_cover phi P 1]
  exact sup_le (hn.trans (sup_le_sup_left
    (show lower phi P ≤ carrier phi P 1 from le_sup_left) _)) le_sup_right

include hP in
/-- Properness uses BOTH the proper parabolic and its diagonal supplement. -/
theorem smaller_intersection_proper (hSP : S ⊔ P = ⊤) (hproper : P < ⊤) :
    lower phi S ⊓ carrier phi P 1 < lower phi S := by
  refine lt_of_le_not_ge inf_le_left ?_
  intro hle
  rw [carrier_intersection P S phi hP] at hle
  have hs : S ≤ S ⊓ P :=
    (Subgroup.map_le_map_iff_of_injective SemidirectProduct.inl_injective).mp hle
  have hsP : S ≤ P := hs.trans inf_le_right
  have hp : (⊤ : Subgroup G) ≤ P := by
    rw [← hSP]
    exact sup_le hsP le_rfl
  exact hproper.not_ge hp

end Feit.E7A1D6LowerRestrictionR39
