import Rainbow.Switch

open Finset
namespace Rainbow.Hinge
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

theorem misses (H : Caps c S B b A) (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (pm : 1 ≤ m) (hm : m ≤ a) (ha : 1 ≤ a)
    (mh : S.card*(2*A) ≤ h*m*m)
    (big : 12*a < (rows c S B d m z).card) :
    (∑ x ∈ S, count (rows c S D d m x) (fun y => c x y ≠ c z y)) ≤
      (2*b+h+1)*a + S.card*(2*d*m) := by
  let W := rows c S B d m z
  have wp : 0 < W.card := Nat.zero_lt_of_lt big
  obtain ⟨u,hu⟩ := card_pos.mp wp
  have cold : ¬ Hot c d z := (mem_sel.mp hu).2.1
  let E := insert z (sel S (Echo c W z) ∪ sel S (Mutual c S univ m z))
  let T := S ∩ E
  have st : T ⊆ S := inter_subset_left
  have lim : T.card ≤ 2*b+h+1 := by
    have cost := echoes H wp (z:=z) (fun w hw =>
      ⟨(mem_sel.mp hw).1,(mem_sel.mp hw).2.2.2.2⟩)
    have twoHeavy : count S (Mutual c S univ m z) ≤ h := by
      apply Nat.le_of_mul_le_mul_right _ pm
      apply Nat.le_of_mul_le_mul_right _ pm
      exact (heavy Subset.rfl (fun i _ => H.all i) z).trans mh
    exact (card_le_card (show T ⊆ E from inter_subset_right)).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add cost twoHeavy)) _))
  have step (x) (_ : x ∈ S) :
      count (rows c S D d m x) (fun y => c x y ≠ c z y) ≤
        count T (fun y => y ∈ rows c S D d m x) + 2*d*m := by
    let Y := sel (rows c S D d m x) (fun y => c x y ≠ c z y ∧ y ∉ T)
    have sub : Y ⊆ S := fun _ e => (mem_sel.mp (mem_sel.mp e).1).1
    have small : Y.card ≤ 2*d*m := by
      by_contra! high
      refine cold ⟨x,promote sub high ?_ (fun _ g => (mem_sel.mp (mem_sel.mp g).1).2.2.1)⟩
      intro y hy
      obtain ⟨r,diff,miss⟩ := mem_sel.mp hy
      have o : y ∉ E := fun l => miss (mem_inter.mpr ⟨sub hy,l⟩)
      have zy : z ≠ y := fun e => o (mem_insert.mpr (.inl e.symm))
      refine ⟨(mem_sel.mp r).2.2.2.1,⟨zy,?_⟩,diff⟩
      by_contra! high'
      have low : (nbr c S {c z y} y).card ≤ m := by
        by_contra! large
        exact o (mem_insert_of_mem (mem_union_right _
          (mem_sel.mpr ⟨sub hy,mem_univ _,high',large⟩)))
      rw [H.sym z y] at low
      exact o (mem_insert_of_mem (mem_union_left _
        (mem_sel.mpr ⟨sub hy,switch H K bad hm ha big r diff ⟨zy.symm,low⟩⟩)))
    apply le_trans _ (Nat.add_le_add_left small _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨r,e⟩ := mem_sel.mp hy
    by_cases p : y ∈ T
    · exact mem_union_left _ (mem_sel.mpr ⟨p,r⟩)
    exact mem_union_right _ (mem_sel.mpr ⟨r,e,p⟩)
  have u := sum_le_sum step
  rw [sum_add_distrib,sum_const,smul_eq_mul,
    swap_count S T (fun x y => y ∈ rows c S D d m x)] at u
  exact u.trans (Nat.add_le_add_right
    ((times T a (fun _ g => column K bad hd (st g))).trans (Nat.mul_le_mul_right _ lim)) _)

theorem cross (H : Caps c S B b A) (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (pm : 1 ≤ m) (hm : m ≤ a) (ha : 1 ≤ a)
    (mh : S.card*(2*A) ≤ h*m*m)
    (large : 14*S.card*a < ∑ x ∈ S, (rows c S B d m x).card) :
    (∑ x ∈ S, (rows c S D d m x).card) ≤
      2*((2*b+h+1)*a + S.card*(2*d*m)) := by
  let Z := sel S (fun z => 12*a < (rows c S B d m z).card)
  have sub : Z ⊆ S := fun _ e => (mem_sel.mp e).1
  have many : 2*a < Z.card := by
    have bd (x) (hx : x ∈ S) : (rows c S B d m x).card ≤
        12*a + if x ∈ Z then S.card else 0 := by
      split_ifs with hx'
      · exact (card_le_card (show rows c S B d m x ⊆ S from fun _ e =>
          (mem_sel.mp e).1)).trans (Nat.le_add_left ..)
      rw [add_zero]
      exact le_of_not_gt (fun p => hx' (mem_sel.mpr ⟨hx,p⟩))
    have s := sum_le_sum bd
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul] at s
    by_contra! few
    linarith only [s,large,Nat.mul_le_mul_right S.card few]
  let R := rows c S D d m
  have step' (x) (_ : x ∈ S) :
      (R x).card*Z.card ≤ 2*(∑ z ∈ Z, count (R x) (fun y => c x y ≠ c z y)) := by
    rw [swap_count Z (R x) (fun z y => c x y ≠ c z y),mul_sum]
    apply below
    intro y hy
    obtain ⟨sy,_,g,i⟩ := mem_sel.mp hy
    have bd : Z.card ≤ count Z (fun z => c x y ≠ c z y) + a := by
      apply le_trans _ (Nat.add_le_add_left (degree_bound K.sym sy (K.small _ i.2)) _)
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro z hz
      by_cases e : c x y = c z y
      · have l : z ≠ y := by
          obtain ⟨w,hw⟩ := card_pos.mp (Nat.zero_lt_of_lt (mem_sel.mp hz).2)
          exact fun eq => (mem_sel.mp hw).2.1 (eq.symm ▸ (show Hot c d y from ⟨x,g⟩))
        exact mem_union_right _ (mem_nbr.mpr ⟨sub hz,l.symm,mem_singleton.mpr
          ((H.sym y z).trans e.symm)⟩)
      exact mem_union_left _ (mem_sel.mpr ⟨hz,e⟩)
    omega
  have s := sum_le_sum step'
  rw [← sum_mul,← mul_sum,sum_comm] at s
  have t := times Z ((2*b+h+1)*a + S.card*(2*d*m)) (f:=fun z =>
    ∑ x ∈ S, count (R x) (fun y => c x y ≠ c z y))
    (fun z hz => misses H K bad hd pm hm ha mh (mem_sel.mp hz).2)
  apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt many)
  unfold R at s t
  linarith only [s,t]

end Rainbow.Hinge
