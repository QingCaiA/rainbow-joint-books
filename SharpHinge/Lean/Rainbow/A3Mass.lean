import Rainbow.A3Pack

/-! Mass captured by the original directed rows, with no ambient
triple-count loss. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

theorem flipOne (f : Deep c d x 1 y) : Deep c d y 1 x := by
  refine ⟨f.1.symm,fun F h => ?_⟩
  obtain ⟨v,u,g,e,l,r⟩ := f.2 F h
  exact ⟨v,g,u,e.symm,r,l⟩

theorem payInk (bad : Absent c d) (hd : 3 ≤ d) (x : V) :
    count S (fun y => Incoming c S m B y x ∧ c x y ∈ ink c d x) ≤ m := by
  let Y := sel S (fun y => Incoming c S m B y x ∧ c x y ∈ ink c d x)
  have sub : Y ⊆ S := fun _ e => (mem_sel.mp e).1
  have k := banned Y x (ink c d x)
    (light_cap sub (fun y hy => (mem_sel.mp hy).2.1.1))
  rw [all_count Y (fun _ p => (mem_sel.mp p).2.2)] at k
  exact k.trans ((Nat.mul_le_mul_right _ (single bad hd x)).trans_eq (one_mul _))

theorem account (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d) (x : V) :
    count S (fun y => Incoming c S m B y x) ≤
      (rows c S B d m x).card + m + count S (stuck c S B d m x) := by
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_left
    (payInk (S:=S) (B:=B) (m:=m) bad hd x) _) _)
  apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y p
  obtain ⟨sy,i⟩ := mem_sel.mp p
  by_cases t : c x y ∈ ink c d x
  · exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨sy,i,t⟩))
  have r : ¬ Deep c d y (d+1) x :=
    fun g => t (mem_sel.mpr ⟨mem_univ _,y,g,H.sym y x⟩)
  by_cases a : Deep c d x (d+1) y
  · have cold : ¬ Hot c d x := by
      rintro ⟨z,g⟩
      have u := unique bad hd g (flipOne (reduceDeep (by omega) a))
      exact t (mem_sel.mpr ⟨mem_univ _,z,g,u.trans (H.sym y x)⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨sy,cold,a,i⟩))
  exact mem_union_right _ (mem_sel.mpr ⟨sy,i,a,r⟩)

theorem sharpCoverage (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d)
    (hs : 8*A ≤ m*m) (pm : 1 ≤ m) (hm : S.card*(2*b) ≤ h*m*m) :
    mass c S B ≤ 40*factor (d+1)*b*b + (44*errorFactor d+2)*S.card*m + S.card*h +
      2*(∑ x ∈ S, (rows c S B d m x).card) := by
  let P := sel S (Hot c d)
  let Q := sel S (fun y => ¬ Hot c d y)
  have hp : P ⊆ S := fun _ p => (mem_sel.mp p).1
  have hq : Q ⊆ S := fun _ p => (mem_sel.mp p).1
  have u := perClass H bad hd hs pm hp (fun _ _ _ e _ => (mem_sel.mp e).2)
  have v := perClass H bad hd hs pm hq (fun _ e _ _ g => ((mem_sel.mp e).2 g).elim)
  have split (x : V) (_ : x ∈ S) : count S (stuck c S B d m x) ≤
      count P (stuck c S B d m x) + count Q (stuck c S B d m x) := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y p
    obtain ⟨sy,t⟩ := mem_sel.mp p
    by_cases hy : Hot c d y
    · exact mem_union_left _ (mem_sel.mpr ⟨mem_sel.mpr ⟨sy,hy⟩,t⟩)
    exact mem_union_right _ (mem_sel.mpr ⟨mem_sel.mpr ⟨sy,hy⟩,t⟩)
  have s := sum_le_sum split
  rw [sum_add_distrib] at s
  have lim (x : V) (_ : x ∈ S) : count S (Mutual c S B m x) ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ pm
    apply Nat.le_of_mul_le_mul_right _ pm
    exact (heavy Subset.rfl H.small x).trans hm
  have inc := incBy H B lim
  rw [swap_count S S (Incoming c S m B)] at inc
  have j := sum_le_sum (s:=S) (fun x _ => account (m:=m) H bad hd x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at j
  linarith only [u,v,s,inc,j]

end Rainbow.Hinge.A3
