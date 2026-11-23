import Feit.E7OddConnectedInvolutionSeriesR39

/-! The connected B3 family uses the same two A1 labels and five principal
B2 labels plus its one cuspidal label. The original Jordan class map
separates y and -y; the actual index-two restriction theorem then supplies
the twelve distinct irreducible restrictions, and the same Spin projection
supplies inflation and central triviality. No restriction, census or
central-triviality conclusion is an input. The actual class-map/Jordan and
cover dictionaries remain precise original source applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalSeriesR50

abbrev Label := Fin 2 × Option (Fin 5)

def principalLabel (i : Fin 2 × Fin 5) : Label := (i.1, some i.2)
def cuspidalLabel (i : Fin 2) : Label := (i, none)

theorem principalLabel_injective : Function.Injective principalLabel := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (Option.some.inj h2)

theorem cuspidalLabel_injective : Function.Injective cuspidalLabel := by
  intro i j h
  exact congrArg Prod.fst h

theorem label_cases (i : Label) :
    (∃ j, principalLabel j=i) ∨ ∃ j, cuspidalLabel j=i := by
  rcases i with ⟨i,j⟩
  cases j with
  | none => exact Or.inr ⟨i,rfl⟩
  | some j => exact Or.inl ⟨(i,j),rfl⟩

variable {D P : Type} [Group D] [Finite D]
  (S : Subgroup D) [S.Normal]
  (epsilon : D ⧸ S →* ℂˣ) (hindex : Nat.card (D ⧸ S)=2) (hne : epsilon≠1)
  (J : Bool → Label → Irr D) (hJ : Function.Injective (J false))
  (classOf : Irr D → P) (parameters : Bool → P)
  (hclass : ∀ b i, classOf (J b i)=parameters b)
  (hparam : parameters false≠parameters true)
  (htwist : ∀ i, (J false i).twist (epsilon.comp (QuotientGroup.mk' S))=J true i)

def selectedSeries : Set (Irr D) := Set.range (J false)
def translatedSeries : Set (Irr D) := Set.range (J true)

include hclass hparam in
theorem original_series_disjoint : Disjoint (selectedSeries J) (translatedSeries J) := by
  apply Set.disjoint_left.mpr
  rintro chi ⟨i,rfl⟩ ⟨j,hj⟩
  have hh := congrArg classOf hj
  rw [hclass,hclass] at hh
  exact hparam hh.symm

include htwist in
theorem original_series_twist (chi : Irr D) (hchi : chi∈selectedSeries J) :
    chi.twist (epsilon.comp (QuotientGroup.mk' S))∈translatedSeries J := by
  obtain ⟨i,rfl⟩ := hchi
  exact ⟨i,(htwist i).symm⟩

include hindex hne hJ hclass hparam htwist in
theorem original_restrictions :
    ∃ rho : Label → OrdinaryIrreducibleCharacter S,
      (∀ i, (rho i).character=(J false i : D → ℂ) ∘ S.subtype) ∧
      Function.Injective (fun i => Irr.ofOrdinary (rho i)) := by
  classical
  have hex (i : Label) : ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character=(J false i : D → ℂ) ∘ S.subtype :=
    E7OddConnectedInvolutionSeriesR39.actual_restriction S
      (selectedSeries J) (translatedSeries J) epsilon hindex hne
      (original_series_disjoint J classOf parameters hclass hparam)
      (original_series_twist S epsilon J htwist) ⟨i,rfl⟩
  choose rho hrho using hex
  refine ⟨rho,hrho,?_⟩
  intro i j he
  apply hJ
  apply E7OddConnectedInvolutionSeriesR39.restriction_injective S
    (selectedSeries J) (translatedSeries J) epsilon hindex hne
    (original_series_disjoint J classOf parameters hclass hparam)
    (original_series_twist S epsilon J htwist) ⟨i,rfl⟩ ⟨j,rfl⟩
  rw [←hrho i,←hrho j]
  funext s
  exact congrArg (fun chi : Irr S => chi s) he

private theorem range_card {I X : Type} [Finite I]
    (f : I → X) (hf : Function.Injective f) : Nat.card (Set.range f)=Nat.card I := by
  let E : I ≃ Set.range f := Equiv.ofBijective
    (fun i => ⟨f i,i,rfl⟩) ⟨by
      intro i j h
      exact hf (congrArg Subtype.val h),by
      rintro ⟨x,i,rfl⟩
      exact ⟨i,rfl⟩⟩
  exact (Nat.card_congr E).symm

include hindex hne hJ hclass hparam htwist in
/-- The SAME original cover has twelve distinct characters, partitioned
into ten principal and two cuspidal labels; its kernel acts trivially. -/
theorem original_inflated_twelve {N : Type} [Group N]
    (pi : N →* S) (hpi : Function.Surjective pi)
    (Z : Subgroup N) (hZ : Z≤pi.ker) :
    ∃ theta : Label → OrdinaryIrreducibleCharacter N,
      (∀ i n, (theta i).character n=J false i (pi n)) ∧
      Function.Injective (fun i => Irr.ofOrdinary (theta i)) ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta i)))=12 ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta (principalLabel i))))=10 ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta (cuspidalLabel i))))=2 ∧
      ∀ i z, z∈Z → (theta i).character z=(theta i).character 1 := by
  classical
  obtain ⟨rho,hrho,hinj⟩ := original_restrictions S epsilon hindex hne J hJ
    classOf parameters hclass hparam htwist
  let theta (i : Label) := (rho i).pullback pi hpi
  have ht (i : Label) (n : N) : (theta i).character n=J false i (pi n) :=
    congrFun (hrho i) (pi n)
  have hi : Function.Injective (fun i => Irr.ofOrdinary (theta i)) := by
    intro i j he
    apply hinj
    apply Irr.ext
    intro s
    obtain ⟨n,rfl⟩ := hpi s
    exact congrArg (fun chi : Irr N => chi n) he
  refine ⟨theta,ht,hi,?_,?_,?_,?_⟩
  · rw [range_card _ hi]
    norm_num [Nat.card_eq_fintype_card,Label]
  · have hp : Function.Injective (fun i => Irr.ofOrdinary (theta (principalLabel i))) :=
      hi.comp principalLabel_injective
    rw [range_card _ hp]
    norm_num [Nat.card_eq_fintype_card]
  · have hp : Function.Injective (fun i => Irr.ofOrdinary (theta (cuspidalLabel i))) :=
      hi.comp cuspidalLabel_injective
    rw [range_card _ hp]
    norm_num [Nat.card_eq_fintype_card]
  · intro i z hz
    rw [ht,ht,MonoidHom.mem_ker.mp (hZ hz),map_one]

set_option pp.maxSteps 20000 in
#check original_restrictions
set_option pp.maxSteps 20000 in
#check original_inflated_twelve
end Feit.B3ConnectedOriginalSeriesR50
