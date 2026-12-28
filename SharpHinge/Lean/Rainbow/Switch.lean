import Rainbow.Rows

open Finset
namespace Rainbow.Hinge
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

def Echo (c : V → V → C) (U : Finset V) (z y : V) :=
  U.card ≤ 2*count U (fun w => y ≠ w ∧ c y w = c z w)

lemma echoes (H : Caps c S B b A) (pos : 0 < U.card)
    (col : ∀ w ∈ U, w ∈ S ∧ c z w ∈ B) :
    count S (Echo c U z) ≤ 2*b := by
  let Y := sel S (Echo c U z)
  have sum := below Y U.card (f:=fun y => 2*count U (fun w => y ≠ w ∧ c y w = c z w))
    (fun _ e => (mem_sel.mp e).2)
  rw [← mul_sum,swap_count Y U (fun y w => y ≠ w ∧ c y w = c z w)] at sum
  have t : (∑ w ∈ U, count Y (fun y => y ≠ w ∧ c y w = c z w)) ≤ U.card*b := by
    apply times
    intro w hw
    apply le_trans _ (degree_bound H.sym (col _ hw).1 (H.small _ (col _ hw).2))
    apply card_le_card
    intro y hy
    obtain ⟨p,ne,e⟩ := mem_sel.mp hy
    exact mem_nbr.mpr ⟨(mem_sel.mp p).1,ne.symm,mem_singleton.mpr ((H.sym w y).trans e)⟩
  change Y.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [sum,t]

/-- A heavy row of the larger tier. If the earlier root differs on a
light column, a single clean triangle suffices to start the entire cone. -/
theorem switch (H : Caps c S B b A) (K : Caps c S D a A) (bad : Absent c d)
    (hm : m ≤ a) (ha : 1 ≤ a)
    (big : 12*a < (rows c S B d m z).card)
    (hy : y ∈ rows c S D d m x) (e : c x y ≠ c z y)
    (l : Light c S m y z) : Echo c (rows c S B d m z) z y := by
  let U := rows c S B d m z
  have su : U ⊆ S := fun _ g => (mem_sel.mp g).1
  have lit (w) (hw : w ∈ U) : Light c S m z w := (mem_sel.mp hw).2.2.2.1
  obtain ⟨sy,cold,g,i⟩ := mem_sel.mp hy
  let F : Finset C := {c x y,c z y}
  have r : count U (fun w => c z w ∈ F) ≤ 2*a := by
    apply (banned U z F (light_cap su lit)).trans
    exact Nat.mul_le_mul (by have t := card_insert_le (c x y) {c z y};rw [card_singleton] at t;exact t) hm
  have q : count U (fun w => c y w ∈ F) ≤ 2*a+1 := by
    apply le_trans _ (card_insert_le y (nbr c S {c x y} y ∪ nbr c S {c y z} y) |>.trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (by have j := degree_bound K.sym sy (K.small _ i.2);have := l.2;omega)) _))
    apply card_le_card
    intro w hw
    obtain ⟨t,u⟩ := mem_sel.mp hw
    by_cases yw : y = w
    · exact mem_insert.mpr (.inl yw.symm)
    apply mem_insert_of_mem
    rw [show F = {c x y,c z y} from rfl,mem_insert,mem_singleton] at u
    rcases u with u|u
    · exact mem_union_left _ (mem_nbr.mpr ⟨su t,yw,mem_singleton.mpr u⟩)
    exact mem_union_right _ (mem_nbr.mpr ⟨su t,yw,mem_singleton.mpr (u.trans (H.sym z y))⟩)
  let P (w : V) := y ≠ w ∧ c y w = c z w
  have all : U.card ≤ count U P + (1 + (count U (fun w => c z w ∈ F) +
      count U (fun w => c y w ∈ F))) := by
    apply le_trans _ (Nat.add_le_add_left (Nat.add_le_add_left (card_union_le _ _) _) _)
    rw [add_comm 1]
    apply le_trans _ (Nat.add_le_add_left (card_insert_le y _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro w hw
    by_cases yw : y = w
    · exact mem_union_right _ (mem_insert.mpr (.inl yw.symm))
    by_cases a1 : c z w ∈ F
    · exact mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_sel.mpr ⟨hw,a1⟩)))
    by_cases a2 : c y w ∈ F
    · exact mem_union_right _ (mem_insert_of_mem (mem_union_right _ (mem_sel.mpr ⟨hw,a2⟩)))
    obtain ⟨_,_,p,_⟩ := mem_sel.mp hw
    simp only [F,mem_insert,mem_singleton,not_or] at a1 a2
    apply mem_union_left
    refine mem_sel.mpr ⟨hw,yw,of_not_not (fun f => bad ⟨x,y,z,w,?_⟩)⟩
    exact ⟨reduceDeep (by omega) g,descend p,fun eq => e (by rw [eq]),
      fun eq => cold (eq.symm ▸ (show Hot c d w from ⟨z,p⟩)),l.1.symm,yw,e,
      a1.1,a1.2,a2.1,a2.2,Ne.symm f,.inl (descend g)⟩
  change 12*a < U.card at big
  change U.card ≤ 2*count U P
  omega

end Rainbow.Hinge
