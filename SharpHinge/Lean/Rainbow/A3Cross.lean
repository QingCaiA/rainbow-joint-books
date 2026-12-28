import Rainbow.CrossTier

/-! CrossTier with different heaviness cutoffs at the two ends.
The centre of the cone has threshold m; the joint can use threshold a. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

def mutual2 (c : V → V → C) (U : Finset V) (B : Finset C) (m a : ℕ) (x y : V) :=
  c x y ∈ B ∧ m < (nbr c U {c x y} x).card ∧ a < (nbr c U {c x y} y).card

theorem heavy2 (sub : U ⊆ S) (C0 : ∀ i ∈ B, mass c S {i} ≤ 2*A)
    (x : V) : count U (mutual2 c U B m a x) * a * m ≤ U.card * (2*A) := by
  let D := B.filter (fun i => m < (nbr c U {i} x).card)
  have cost : D.card * m ≤ U.card := by
    have f := below D m (f := fun i => (nbr c U {i} x).card)
      (fun _ h => (mem_filter.mp h).2.le)
    apply f.trans
    simp only [nbr,card_eq_sum_ones,sum_filter,mem_singleton]
    rw [sum_comm]
    have bnd (y : V) (_ : y ∈ U) :
        (∑ i ∈ D, if x ≠ y ∧ c x y = i then 1 else 0) ≤ 1 := by
      by_cases e : x = y
      · simp [e]
      simp [e]
      split <;> omega
    simpa using times U 1 bnd
  let F i := sel U (fun y => a < (nbr c U {i} y).card)
  have cap (i) (hi : i ∈ D) : (F i).card*a ≤ 2*A :=
    (below (F i) a (f := fun y => (nbr c U {i} y).card)
      fun y hy => (mem_sel.mp hy).2.le).trans
      ((total_rows sub (show F i ⊆ S from fun _ h => sub (mem_sel.mp h).1) _).trans
        (C0 _ (mem_filter.mp hi).1))
  have su : sel U (mutual2 c U B m a x) ⊆ D.biUnion F := by
    intro y hy
    obtain ⟨uy,b',a,g⟩ := mem_sel.mp hy
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨b',a⟩,mem_sel.mpr ⟨uy,g⟩⟩
  have h := Nat.mul_le_mul_right a ((card_le_card su).trans card_biUnion_le)
  rw [sum_mul] at h
  apply (Nat.mul_le_mul_right m (h.trans (times D _ cap))).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ cost

theorem switch2 (H : Caps c S B b A) (K : Caps c S D a A) (bad : Absent c d)
    (hm : m ≤ a) (ha : 1 ≤ a)
    (big : 12*a < (rows c S B d m z).card)
    (hy : y ∈ rows c S D d m x) (e : c x y ≠ c z y)
    (l : Light c S a y z) : Echo c (rows c S B d m z) z y := by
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

theorem misses2 (H : Caps c S B b A) (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (pm : 1 ≤ m) (hm : m ≤ a) (ha : 1 ≤ a)
    (mh : S.card*(2*A) ≤ h*a*m)
    (big : 12*a < (rows c S B d m z).card) :
    (∑ x ∈ S, count (rows c S D d m x) (fun y => c x y ≠ c z y)) ≤
      (2*b+h+1)*a + S.card*(2*d*m) := by
  let W := rows c S B d m z
  have wp : 0 < W.card := Nat.zero_lt_of_lt big
  obtain ⟨u,hu⟩ := card_pos.mp wp
  have cold : ¬ Hot c d z := (mem_sel.mp hu).2.1
  let E := insert z (sel S (Echo c W z) ∪ sel S (mutual2 c S univ m a z))
  let T := S ∩ E
  have st : T ⊆ S := inter_subset_left
  have lim : T.card ≤ 2*b+h+1 := by
    have cost := echoes H wp (z:=z) (fun w hw =>
      ⟨(mem_sel.mp hw).1,(mem_sel.mp hw).2.2.2.2⟩)
    have twoHeavy : count S (mutual2 c S univ m a z) ≤ h := by
      apply Nat.le_of_mul_le_mul_right _ ha
      apply Nat.le_of_mul_le_mul_right _ pm
      exact (heavy2 Subset.rfl (fun i _ => H.all i) z).trans mh
    exact (card_le_card (show T ⊆ E from inter_subset_right)).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add cost twoHeavy)) _))
  have step (x) (_ : x ∈ S) :
      count (rows c S D d m x) (fun y => c x y ≠ c z y) ≤
        count T (fun y => y ∈ rows c S D d m x) + 2*d*m := by
    let Y := sel (rows c S D d m x) (fun y => c x y ≠ c z y ∧ y ∉ T)
    have sub : Y ⊆ S := fun _ e => (mem_sel.mp (mem_sel.mp e).1).1
    have small : Y.card ≤ 2*d*m := by
      apply le_of_not_gt
      intro high
      refine cold ⟨x,promote sub high ?_ (fun _ g => (mem_sel.mp (mem_sel.mp g).1).2.2.1)⟩
      intro y hy
      obtain ⟨r,diff,miss⟩ := mem_sel.mp hy
      have o : y ∉ E := fun l => miss (mem_inter.mpr ⟨sub hy,l⟩)
      have zy : z ≠ y := fun e => o (mem_insert.mpr (.inl e.symm))
      refine ⟨(mem_sel.mp r).2.2.2.1,⟨zy,?_⟩,diff⟩
      by_contra! high'
      have low : (nbr c S {c z y} y).card ≤ a := by
        by_contra! large
        exact o (mem_insert_of_mem (mem_union_right _
          (mem_sel.mpr ⟨sub hy,mem_univ _,high',large⟩)))
      rw [H.sym z y] at low
      exact o (mem_insert_of_mem (mem_union_left _
        (mem_sel.mpr ⟨sub hy,switch2 H K bad hm ha big r diff ⟨zy.symm,low⟩⟩)))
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

theorem cross2 (H : Caps c S B b A) (K : Caps c S D a A) (bad : Absent c d) (hd : 3 ≤ d)
    (pm : 1 ≤ m) (hm : m ≤ a) (ha : 1 ≤ a)
    (mh : S.card*(2*A) ≤ h*a*m)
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
    (fun z hz => misses2 H K bad hd pm hm ha mh (mem_sel.mp hz).2)
  apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt many)
  unfold R at s t
  linarith only [s,t]

end Rainbow.Hinge.A3
