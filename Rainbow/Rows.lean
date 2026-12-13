import Rainbow.Incidence

open Finset
namespace Rainbow.Hinge
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

def Ready (c : V → V → C) (S : Finset V) (B : Finset C) (d m : ℕ) (x y : V) :=
  ¬ Hot c d x ∧ Deep c d x (d+1) y ∧ Incoming c S m B y x

noncomputable def rows (c : V → V → C) (S : Finset V) (B : Finset C) (d m : ℕ) (x : V) :=
  sel S (Ready c S B d m x)

lemma coverage (H : Caps c S B b A) (pm : 1 ≤ m) (ph : 1 ≤ h)
    (mh : S.card*(2*A) ≤ h*m*m) (hb : h ≤ b) (hs : A ≤ m*m)
    (space : S.card*(errorFactor d*m) ≤ h*h)
    (bad : Absent c d) (hd : 3 ≤ d) :
    mass c S B ≤ 96*b*b + 5*S.card*h + 2*(∑ x ∈ S,(rows c S B d m x).card) := by
  let P := sel S (Hot c d)
  have sub : P ⊆ S := fun _ g => (mem_sel.mp g).1
  have s := card_le_card sub
  have small := H.sub sub (Subset.refl B)
  have u : (∑ x ∈ P, load c P B m (fun _ _ => True) x) ≤ 24*b*b + P.card*h := by
    apply residual small pm ph ((Nat.mul_le_mul_right _ s).trans mh) hb
    have hot := hot_pairs small bad hd (fun _ g => (mem_sel.mp g).2) hs
    refine le_trans ?_ (hot.trans ?_)
    · apply sum_le_sum
      intro x _
      exact sum_le_sum fun z _ => smaller fun _ _ e => e.2
    rw [mul_assoc,mul_assoc _ h]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ s).trans space)
  have v : (∑ x ∈ S, load c S B m (Rejected c d) x) ≤ 24*b*b + S.card*h := by
    apply residual H pm ph mh hb
    rw [mul_assoc]
    apply times
    intro x _
    apply le_trans _ space
    apply times
    intro z _
    exact (weak_pair (d:=d) H hs pm x z).trans (Nat.mul_le_mul_right _ (by unfold errorFactor;omega))
  have main (x) (hx : x ∈ S) :
      count S (fun y => Incoming c S m B y x) ≤
      (if x ∈ P then load c P B m (fun _ _ => True) x else 0) +
      load c S B m (Rejected c d) x + (rows c S B d m x).card := by
    let K := if x ∈ P then sel P (fun y => True ∧ Incoming c P m B y x) else ∅
    have eq : (if x ∈ P then load c P B m (fun _ _ => True) x else 0) = K.card := by
      unfold K load
      split <;> rfl
    rw [eq]
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨sy,i⟩ := mem_sel.mp hy
    by_cases r : Rejected c d x y
    · exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨sy,r,i⟩))
    by_cases t : Hot c d x
    · have py : y ∈ P := mem_sel.mpr ⟨sy,of_not_not (fun e => r (.inl e))⟩
      have px : x ∈ P := mem_sel.mpr ⟨hx,t⟩
      apply mem_union_left
      apply mem_union_left
      rw [show K = sel P (fun y => True ∧ Incoming c P m B y x) from if_pos px]
      exact mem_sel.mpr ⟨py,trivial,⟨i.1.1,(card_le_card (filter_subset_filter _ sub)).trans i.1.2⟩,i.2⟩
    exact mem_union_right _ (mem_sel.mpr ⟨sy,t,of_not_not (fun e => r (.inr ⟨t,e⟩)),i⟩)
  have a := sum_le_sum main
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at a
  have inc := incoming_sum H Subset.rfl pm mh B
  rw [swap_count S S (Incoming c S m B)] at inc
  linarith only [inc,a,u,v,Nat.mul_le_mul_right h s]

theorem column (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d) (hy : y ∈ S) :
    count S (fun x => y ∈ rows c S B d m x) ≤ b := by
  by_cases ex : ∃ x ∈ S, y ∈ rows c S B d m x
  · obtain ⟨x,_,f⟩ := ex
    obtain ⟨_,_,g,i⟩ := mem_sel.mp f
    apply le_trans _ (degree_bound H.sym hy (H.small _ i.2))
    apply card_le_card
    intro z hz
    obtain ⟨sz,e⟩ := mem_sel.mp hz
    obtain ⟨_,_,k,_⟩ := mem_sel.mp e
    exact mem_nbr.mpr ⟨sz,k.1.symm,mem_singleton.mpr
      ((H.sym y z).trans (unique bad hd g (reduceDeep (by omega) k)).symm)⟩
  have e : sel S (fun x => y ∈ rows c S B d m x) = ∅ :=
    eq_empty_iff_forall_not_mem.mpr fun u g => ex ⟨u,(mem_sel.mp g).1,(mem_sel.mp g).2⟩
  simp [count,e]

end Rainbow.Hinge
