import Rainbow.A3Result

namespace Rainbow.Hinge.Match
open Finset Book Canopy Defect A3
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T U Y W Z I : Finset V} {c : V → V → C} {B D : Finset C} {x y z w v : V}
  {b A q m d h a t r s l : ℕ}

def Miss (c : V → V → C) (z x w v : V) :=
  (x ≠ w ∧ c x w = c z w) ∨ (w ≠ v ∧ c w v = c z w) ∨ c x v ∈ ({c z w,c x w} : Finset C)

lemma transfer (H : Caps c S B b A) (bad : Absent c d)
    (hw : w ∈ rows c S B d m z) (hv : v ∈ rows c S B d m x)
    (p : ¬ Miss c z x w v) (r : ¬ Miss c x z v w) : c w v = c x w := by
  obtain ⟨_,cz,zw,_⟩ := mem_sel.mp hw
  obtain ⟨_,cx,xv,_⟩ := mem_sel.mp hv
  have xw : x ≠ w := fun e => cx (e.symm ▸ (show Hot c d w from ⟨z,zw⟩))
  have zv : z ≠ v := fun e => cz (e.symm ▸ (show Hot c d v from ⟨x,xv⟩))
  have diff : c z w ≠ c x w := fun u => p (.inl ⟨xw,u.symm⟩)
  have lo : c x v ≠ c z w ∧ c x v ≠ c x w := by
    have no : c x v ∉ ({c z w,c x w} : Finset C) := fun h => p (.inr (.inr h))
    simpa using no
  have wv : w ≠ v := fun e => lo.2 (by rw [e])
  by_contra h
  exact bad ⟨z,w,x,v,reduceDeep (by omega) zw,descend xv,fun e => diff (by rw [e]),
    zv,xw,wv,diff,lo.1,lo.2,fun e => p (.inr (.inl ⟨wv,e⟩)),h,
    fun e => r (.inr (.inl ⟨wv.symm,(H.sym v w).trans e.symm⟩)),.inl (descend zw)⟩

lemma denseBox (H : Caps c S B b (a*a)) (bad : Absent c d)
    (sw : W ⊆ rows c S B d m z) (su : U ⊆ rows c S B d m x) :
    W.card * U.card ≤
      (∑ w ∈ W, count U (Miss c z x w)) + (∑ v ∈ U, count W (Miss c x z v)) +
      6*a*(W.card+U.card) := by
  let L := fun w => ({c x w,c z w} : Finset C)
  let G := fun w v => w ≠ v ∧ c w v ∈ (univ : Finset C) ∧ c w v ∈ L w ∧ c w v ∈ L v
  have sub : W ∪ U ⊆ S := fun _ e => (mem_union.mp e).elim
    (fun p => (mem_sel.mp (sw p)).1) (fun p => (mem_sel.mp (su p)).1)
  have ok : ∀ i ∈ (univ : Finset C), mass c S {i} ≤ 2*(a*a) := fun i _ => H.all i
  have card : ∀ v ∈ W ∪ U, (L v).card ≤ 2 := fun v _ => by
    have h := card_insert_le (c x v) {c z v}
    rw [card_singleton] at h
    exact h
  have bound : (∑ w ∈ W, count (W ∪ U) (G w)) ≤ 6*a*(W.card+U.card) := by
    apply le_trans (sum_le_sum_of_subset (show W ⊆ W ∪ U from subset_union_left))
    apply le_trans (both sub L ok card (le_refl (a*a)))
    linarith only [Nat.mul_le_mul_left a (card_union_le W U)]
  have one (w) (hw : w ∈ W) :
      U.card ≤ count U (Miss c z x w) + count U (fun v => Miss c x z v w) +
        count (W ∪ U) (G w) := by
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro v hv
    by_cases p : Miss c z x w v
    · exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨hv,p⟩))
    by_cases r : Miss c x z v w
    · exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨hv,r⟩))
    have i := transfer H bad (sw hw) (su hv) p r
    have j := (H.sym w v).trans (transfer H bad (su hv) (sw hw) r p)
    exact mem_union_right _ (mem_sel.mpr ⟨mem_union_right _ hv,
      fun e => p (.inr (.inr (by rw [e];simp))),mem_univ _,mem_insert.mpr (.inl i),
      mem_insert_of_mem (mem_singleton.mpr j)⟩)
  have h1 := below W _ one
  rw [sum_add_distrib,sum_add_distrib,← swap_count U W (Miss c x z)] at h1
  exact h1.trans (Nat.add_le_add_left bound _)

lemma column (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d) (sv : v ∈ S)
    (si : I ⊆ S) : count I (fun x => v ∈ rows c S B d m x) ≤ b := by
  let T := sel I (fun x => v ∈ rows c S B d m x)
  rcases T.eq_empty_or_nonempty with p|⟨z,hz⟩
  · change T.card ≤ _
    simp [p]
  obtain ⟨_,_,fz,iz⟩ := mem_sel.mp (mem_sel.mp hz).2
  apply le_trans _ (degree_bound H.sym sv (H.small _ iz.2))
  apply card_le_card
  intro x hx
  obtain ⟨ix,g⟩ := mem_sel.mp hx
  have f := (mem_sel.mp g).2.2.1
  exact mem_nbr.mpr ⟨si ix,f.1.symm,mem_singleton.mpr
    ((H.sym v x).trans (unique bad hd fz (reduceDeep (by omega) f)).symm)⟩

lemma acrossRows (H : Caps c S B b A) (bad : Absent c d) (hd : 3 ≤ d) (si : I ⊆ S)
    (hw : w ∈ rows c S B d m z)
    (hi : ∀ x ∈ I, (rows c S B d m x).card ≤ q*b) :
    (∑ x ∈ I, count (rows c S B d m x) (Miss c z x w)) ≤
       b*(q*b)+b*b+I.card*(2*m) := by
  let U := nbr c S {c z w} w
  obtain ⟨sw,_,_,j⟩ := mem_sel.mp hw
  have cu : U.card ≤ b := degree_bound H.sym sw (H.small _ j.2)
  let R := rows c S B d m
  have step (x) (hx : x ∈ I) :
      count (R x) (Miss c z x w) ≤ (if x ∈ U then q*b else 0) +
        count U (fun v => v ∈ R x) + 2*m := by
    by_cases u : x ∈ U
    · rw [if_pos u]
      exact (card_le_card (filter_subset _ _)).trans
        ((hi x hx).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    rw [if_neg u,zero_add]
    let F : Finset C := {c z w,c x w}
    have lim : count (R x) (fun v => c x v ∈ F) ≤ 2*m := by
      have sub : R x ⊆ S := fun _ e => (mem_sel.mp e).1
      apply (banned (R x) x F (light_cap sub (fun _ e => (mem_sel.mp e).2.2.2.1))).trans
      have k := card_insert_le (c z w) {c x w}
      rw [card_singleton] at k
      exact Nat.mul_le_mul_right _ k
    apply le_trans _ (Nat.add_le_add_left lim _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro v hv
    obtain ⟨rv,g|g|g⟩ := mem_sel.mp hv
    · exact (u (mem_nbr.mpr ⟨si hx,g.1.symm,mem_singleton.mpr ((H.sym w x).trans g.2)⟩)).elim
    · exact mem_union_left _ (mem_sel.mpr ⟨mem_nbr.mpr ⟨(mem_sel.mp rv).1,g.1,
        mem_singleton.mpr g.2⟩,rv⟩)
    exact mem_union_right _ (mem_sel.mpr ⟨rv,g⟩)
  have g := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    sum_const,smul_eq_mul,← swap_count U I (fun v x => v ∈ R x)] at g
  have use : (I.filter fun x => x ∈ U).card ≤ b :=
    (card_le_card (fun _ h => (mem_filter.mp h).2)).trans cu
  apply g.trans
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ use) ?_) le_rfl
  exact (times U b (fun _ p => column H bad hd (mem_nbr.mp p).1 si)).trans
    (Nat.mul_le_mul_right _ cu)

end Rainbow.Hinge.Match
