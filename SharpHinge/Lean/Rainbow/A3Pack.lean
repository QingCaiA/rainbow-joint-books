import Rainbow.A3Local

/-! Pack disjoint groups of columns. All observers are remeasured inside
the same final subset, and the designated colour is allowed to vary by column. -/
open Finset
namespace Rainbow.Hinge.A3
open Book Canopy Defect
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z : Finset V} {c : V → V → C} {B D : Finset C} {x y z w : V}
  {b A q m d h a : ℕ}

theorem blockLight (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d)
    (hs : A ≤ m*m) (pm : 1 ≤ m) (sz : Z ⊆ S) (hom : Uniform c d Z)
    (sy : Y ⊆ Z) (hy : ∀ y ∈ Y, stuck c S B d m x y)
    (few : count S (twin c d x) ≤ b) (big : 8*(errorFactor d*m) < Y.card) :
    8*(∑ z ∈ Z, count Y (Light c Z m z)) ≤ (Z.card+16*b)*Y.card := by
  let matchAt (z y : V) := z ≠ y ∧ c x y = c z y
  have same : (∑ z ∈ Z, count Y (matchAt z)) ≤ Y.card*b := by
    rw [swap_count Z Y matchAt]
    apply times
    intro y p
    apply le_trans _ (degree_bound H.sym (sz (sy p)) (H.small _ (hy y p).1.2))
    apply card_le_card
    intro z h
    obtain ⟨hz,l,e⟩ := mem_sel.mp h
    exact mem_nbr.mpr ⟨sz hz,l.symm,mem_singleton.mpr ((H.sym y z).trans e.symm)⟩
  have cost : (∑ z ∈ Z, if twin c d x z then Y.card else 0) ≤ b*Y.card := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    exact (card_le_card (filter_subset_filter _ sz)).trans few
  have step (z) (hz : z ∈ Z) :
      count Y (Light c Z m z) ≤ count Y (matchAt z) + errorFactor d*m +
        (if twin c d x z then Y.card else 0) := by
    split_ifs with h
    · exact (card_le_card (filter_subset _ _)).trans (Nat.le_add_left ..)
    rw [add_zero]
    let L := sel Y (fun y => Light c Z m z y ∧ c x y ≠ c z y)
    have l : L.card ≤ errorFactor d*m := by
      apply localSplit (x:=x) H bad hd hs pm sz hom (fun _ e => sy (mem_sel.mp e).1) hz h
      exact fun y p => ⟨hy _ (mem_sel.mp p).1,(mem_sel.mp p).2⟩
    apply le_trans _ (Nat.add_le_add_left l _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y p
    obtain ⟨uy,lit⟩ := mem_sel.mp p
    by_cases eq : c x y = c z y
    · exact mem_union_left _ (mem_sel.mpr ⟨uy,lit.1,eq⟩)
    exact mem_union_right _ (mem_sel.mpr ⟨uy,lit,eq⟩)
  have s := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at s
  linarith only [s,same,cost,Nat.mul_le_mul_left Z.card big.le]

theorem collectBlocks (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d)
    (hs : A ≤ m*m) (pm : 1 ≤ m) (sw : W ⊆ S) (hom : Uniform c d W) (st : T ⊆ W) :
    ∃ U ⊆ T, (∀ x ∈ S, count S (twin c d x) ≤ b →
        count (T \ U) (stuck c S B d m x) ≤ 8*(errorFactor d*m)) ∧
      ∀ Z ⊆ W, U ⊆ Z →
        8*(∑ z ∈ Z, count U (Light c Z m z)) ≤ (Z.card+16*b)*U.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∀ x ∈ S, count S (twin c d x) ≤ b →
        count T (stuck c S B d m x) ≤ 8*(errorFactor d*m)
    · exact ⟨∅,empty_subset _,by simpa,by simp [count,sel]⟩
    push_neg at h
    obtain ⟨x,_,few,big⟩ := h
    let Y := sel T (stuck c S B d m x)
    have sy : Y ⊆ T := fun _ e => (mem_sel.mp e).1
    have lt : T \ Y ⊂ T := by
      have n : 0 < Y.card := Nat.zero_lt_of_lt big
      exact Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by
        have j := card_sdiff_add_card_eq_card sy
        rw [e] at j
        omega⟩
    obtain ⟨U,su,rest,low⟩ := ih _ lt (sdiff_subset.trans st)
    refine ⟨Y ∪ U,union_subset sy (su.trans sdiff_subset),?_,?_⟩
    · rw [show T \ (Y ∪ U) = (T \ Y) \ U by ext; simp [and_assoc]]
      exact rest
    intro Z sz uz
    have j := low Z sz (Subset.trans subset_union_right uz)
    have hz : Uniform c d Z := fun _ p _ q => hom _ (sz p) _ (sz q)
    have k := blockLight H bad hd hs pm (sz.trans sw) hz (Y:=Y)
      (Subset.trans subset_union_left uz) (fun _ p => (mem_sel.mp p).2) few big
    have dj : Disjoint Y U := Disjoint.mono_right su disjoint_sdiff
    have step (z : V) (_ : z ∈ Z) :
        count (Y ∪ U) (Light c Z m z) ≤ count Y (Light c Z m z) + count U (Light c Z m z) := by
      unfold count sel
      rw [filter_union]
      exact card_union_le _ _
    have s := sum_le_sum step
    rw [sum_add_distrib] at s
    rw [card_union_of_disjoint dj,mul_add]
    exact (Nat.mul_le_mul_left _ s).trans (by rw [mul_add];exact Nat.add_le_add k j)

/-- The incidence inequality of Profiles with an explicit two-heavy budget. -/
theorem incBy (H : Caps c S B b A)
    (D : Finset C) (lim : ∀ x ∈ T, count T (Mutual c S D m x) ≤ h) :
    mass c T D ≤ 2*(∑ y ∈ T, count T (Incoming c S m D y)) + T.card*h := by
  let R (y x : V) := Incoming c S m D y x
  let P := Mutual c S D m
  have step (x : V) (hx : x ∈ T) : (nbr c T D x).card ≤
      count T (R x) + (count T (fun y => R y x) + h) := by
    have small : count T (P x) ≤ h := lim x hx
    apply le_trans _ (Nat.add_le_add_left (Nat.add_le_add_left small _) _)
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨ty,ne,d⟩ := mem_nbr.mp hy
    by_cases a : (nbr c S {c x y} x).card ≤ m
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨ty,⟨ne,a⟩,d⟩))
    by_cases l : (nbr c S {c x y} y).card ≤ m
    · apply mem_union_left
      exact mem_sel.mpr ⟨ty,⟨ne.symm,by rw [H.sym y x];exact l⟩,by rw [H.sym y x];exact d⟩
    exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨ty,d,by omega,by omega⟩))
  rw [mass_rows]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,sum_add_distrib,← swap_count T T R,sum_const,smul_eq_mul]
  rw [← add_assoc, two_mul]


theorem packedSize (H : Caps c S B b A) (su : U ⊆ S) (hs : 8*A ≤ m*m) (pm : 1 ≤ m)
    (low : 8*(∑ z ∈ U, count U (Light c U m z)) ≤ (U.card+16*b)*U.card) :
    U.card ≤ 10*b := by
  have lim (x : V) (_ : x ∈ U) : count U (Mutual c U univ m x) ≤ U.card/4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pm pm)
    have r := heavy (c := c) (B := univ) su (fun i _ => H.all i) (m := m) x
    linarith only [r,Nat.mul_le_mul_left U.card hs]
  have t := incBy (H.sub su (Subset.refl B)) univ lim
  rw [swap_count U U (Incoming c U m univ)] at t
  have all : U.card*U.card ≤ mass c U univ + U.card := by
    rw [mass_rows]
    have f := below U U.card (f := fun x => (nbr c U univ x).card + 1) (by
      intro x hx
      have e : nbr c U univ x = U.erase x := by ext; simp [mem_nbr,ne_comm,and_comm]
      change U.card ≤ (nbr c U univ x).card + 1
      rw [e,card_erase_add_one hx])
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] using f
  have j : (∑ x ∈ U, count U (fun y => Incoming c U m univ y x)) ≤
      (∑ z ∈ U, count U (Light c U m z)) :=
    sum_le_sum fun _ _ => smaller (fun _ _ i => i.1)
  rcases U.eq_empty_or_nonempty with rfl|ne
  · simp
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
  linarith only [t,all,j,low,Nat.mul_le_mul_left U.card (Nat.div_mul_le_self U.card 4),
    Nat.mul_le_mul_left U.card H.pos]

theorem perClass (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d)
    (hs : 8*A ≤ m*m) (pm : 1 ≤ m) (sw : W ⊆ S) (hom : Uniform c d W) :
    (∑ x ∈ S, count W (stuck c S B d m x)) ≤
      10*factor (d+1)*b*b + 11*errorFactor d*S.card*m := by
  obtain ⟨U,su,rest,low⟩ := collectBlocks H bad hd (by omega : A ≤ m*m) pm sw hom Subset.rfl
  have us := su.trans sw
  have small := packedSize H us hs pm (low U su Subset.rfl)
  have left : (∑ x ∈ S, count U (stuck c S B d m x)) ≤ 10*b*(factor (d+1)*b) := by
    rw [swap_count S U (stuck c S B d m)]
    exact (times U _ (fun _ p => stuckCol H (us p))).trans (Nat.mul_le_mul_right _ small)
  have step (x) (hx : x ∈ S) : count W (stuck c S B d m x) ≤
      count U (stuck c S B d m x) + 8*(errorFactor d*m) +
      factor (d+1)*count S (twin c d x) := by
    by_cases h : count S (twin c d x) ≤ b
    · apply le_trans _ (Nat.le_add_right ..)
      apply le_trans _ (Nat.add_le_add_left (rest x hx h) _)
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro y hy
      obtain ⟨p,t⟩ := mem_sel.mp hy
      by_cases l : y ∈ U
      · exact mem_union_left _ (mem_sel.mpr ⟨l,t⟩)
      exact mem_union_right _ (mem_sel.mpr ⟨mem_sdiff.mpr ⟨p,l⟩,t⟩)
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (Nat.mul_le_mul_left _ (le_of_not_ge h))
    exact (card_le_card (show sel W (stuck c S B d m x) ⊆ sel S (stuck c S B d m x) from
      fun _ p => mem_sel.mpr ⟨sw (mem_sel.mp p).1,(mem_sel.mp p).2⟩)).trans (stuckRow H hx)
  have e := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at e
  have twins : (∑ x ∈ S, count S (twin c d x)) ≤ 3*S.card*1*m :=
    both Subset.rfl (ink c d) (fun i _ => H.all i) (fun x _ => single bad hd x) (by omega)
  have up : factor (d+1) ≤ errorFactor d := by unfold errorFactor;omega
  linarith only [e,left,Nat.mul_le_mul_left (factor (d+1)) twins,
    Nat.mul_le_mul_right (S.card*m) up]

end Rainbow.Hinge.A3
