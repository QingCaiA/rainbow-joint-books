import Rainbow.Spine
import Rainbow.Blocks

namespace Rainbow.Hinge
open Finset Graph Defect Cone Overlap
variable {W : Type*} [DecidableEq W] {G : W → W → Prop}
  {A B X : Finset W} {j a b : W} {k : ℕ}

/-- The book has two named centres. If it has more than one page, the
joint must have at most one neighbour other than the cone point in A. -/
def Arm (G : W → W → Prop) (A B : Finset W) (j : W) :=
  ∃ a b, Centre A G a ∧ a ≠ j ∧ Leaves G (A.erase a) ∧
    Centre B G j ∧ Centre B G b ∧ b ≠ j ∧ Leaves G (B.erase j) ∧
    (B.card = 3 ∨ ∀ i ∈ A.erase a, ∀ u ∈ A.erase a, G j i → G j u → i = u)

def Test (G : W → W → Prop) (A B : Finset W) (j : W) :=
  Leaves G ((A ∪ B).erase j) ∨ Arm G A B j ∨ Arm G B A j

lemma meet (inter : A ∩ B = {j}) : j ∈ A ∧ j ∈ B :=
  mem_inter.mp (by rw [inter];simp : j ∈ A ∩ B)

lemma away (inter : A ∩ B = {j}) (hb : b ∈ B) (ne : b ≠ j) : b ∉ A := by
  intro h
  exact ne (mem_singleton.mp (inter ▸ (mem_inter.mpr ⟨h,hb⟩ : b ∈ A ∩ B) : b ∈ ({j}:Finset W)))

omit [DecidableEq W] in
theorem path (sym : ∀ u v, G u v → G v u)
    {t : W} (e : Thick G X b j) (f : Thick G X j a) (g : Thick G X a t)
    (ba : b ≠ a) (jt : j ≠ t) : ¬ Stars G X := by
  rintro ⟨s,cut,one⟩
  have l : s j ≠ true := fun h => ba (one _ _ _ (thick_swap sym e) f h)
  have r : s a ≠ true := fun h => jt (one _ _ _ (thick_swap sym f) g h)
  exact cut _ _ f ((Bool.eq_false_iff.mpr l).trans (Bool.eq_false_iff.mpr r).symm)

lemma two_in_book (al : Centre B G b) (bl : Centre B G j) (bj : b ≠ j)
    (size : 4 ≤ B.card) (sub : B ⊆ X) : Thick G X b j := by
  have p := card_erase_add_one al.1
  have q := card_erase_add_one (mem_erase.mpr ⟨bj.symm,bl.1⟩ : j ∈ B.erase b)
  obtain ⟨z,hz,w,hw,d⟩ := one_lt_card.mp (show 1 < ((B.erase b).erase j).card by omega)
  obtain ⟨zj,zs⟩ := mem_erase.mp hz
  obtain ⟨wj,ws⟩ := mem_erase.mp hw
  obtain ⟨zb,zm⟩ := mem_erase.mp zs
  obtain ⟨wb,wm⟩ := mem_erase.mp ws
  exact ⟨sub al.1,sub bl.1,al.2 _ bl.1 bj.symm,z,sub zm,w,sub wm,d,
    al.2 _ zm zb,bl.2 _ zm zj,al.2 _ wm wb,bl.2 _ wm wj⟩

variable [DecidableRel G]

lemma second (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (aj : a ≠ j) (ja : j ∈ A) (al : Centre A G a) (miss : ¬ Centre A G j)
    (dense : 4*A.card ≤ twiceEdges G A + 6) (sub : A ⊆ X) :
    ∃ t, j ≠ t ∧ Thick G X a t := by
  classical
  let T := A.erase a
  have jt : j ∈ T := mem_erase.mpr ⟨aj.symm,ja⟩
  have st : T ⊆ A := erase_subset ..
  have edge := edge_insert sym loop (show a ∉ T from not_mem_erase _ _)
  rw [show insert a T = A from insert_erase al.1] at edge
  have cap := card_le_card (show T.filter (G a) ⊆ T from filter_subset ..)
  have size : T.card+1 = A.card := card_erase_add_one al.1
  by_contra! no
  have low (t) (ht : t ∈ T.erase j) : (T.filter (G t)).card ≤ 1 := by
    obtain ⟨tj,m⟩ := mem_erase.mp ht
    by_contra! big
    obtain ⟨z,hz,w,hw,d⟩ := one_lt_card.mp big
    obtain ⟨zt,g⟩ := mem_filter.mp hz
    obtain ⟨wt,h⟩ := mem_filter.mp hw
    have u (v) (hv : v ∈ T) := al.2 _ (st hv) (mem_erase.mp hv).1
    exact no t tj.symm ⟨sub al.1,sub (st m),u t m,z,sub (st zt),w,sub (st wt),d,u z zt,g,u w wt,h⟩
  have small := Book.times _ 1 low
  have cut : T.filter (G j) ⊂ T.erase j := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => ?_,fun eq => miss ⟨ja,?_⟩⟩
    · obtain ⟨m,g⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨fun e => loop _ (e ▸ g),m⟩
    intro i hi d
    by_cases e : i = a
    · rw [e]; exact sym _ _ (al.2 _ ja aj.symm)
    exact (mem_filter.mp (eq.symm ▸ (mem_erase.mpr ⟨d,mem_erase.mpr ⟨e,hi⟩⟩ : i ∈ T.erase j)
      : i ∈ T.filter (G j))).2
  have strict := card_lt_card cut
  have num := card_erase_add_one jt
  have tot : (∑ t ∈ T.erase j, (T.filter (G t)).card) + (T.filter (G j)).card = twiceEdges G T :=
    sum_erase_add _ _ jt
  omega

theorem arm_of_stars (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (inter : A ∩ B = {j}) (hb : 3 ≤ B.card) (da : 4*A.card ≤ twiceEdges G A + 6)
    (miss : ¬ Centre A G j) (jc : Centre B G j) (ac : Centre A G a) (aj : a ≠ j)
    (bc : Centre B G b) (bj : b ≠ j) (fa : Leaves G (A.erase a)) (fb : Leaves G (B.erase j))
    (stars : Stars G (A ∪ B)) : Arm G A B j := by
  refine ⟨a,b,ac,aj,fa,jc,bc,bj,fb,?_⟩
  by_cases u : B.card = 3
  · exact .inl u
  right
  intro i hi r hr gi gr
  by_contra d
  have m : j ∈ A := (meet inter).1
  have l := two_in_book bc jc bj (by omega) (X:=A ∪ B) subset_union_right
  obtain ⟨t,ne,h⟩ := second sym loop aj m ac miss da (X:=A ∪ B) subset_union_left
  have sub : A.erase a ⊆ A ∪ B := (erase_subset ..).trans subset_union_left
  have f (v) (hv : v ∈ A.erase a) := ac.2 _ (mem_erase.mp hv).2 (mem_erase.mp hv).1
  exact path sym l ⟨mem_union_left _ m,mem_union_left _ ac.1,sym _ _ (ac.2 _ m aj.symm),
      i,sub hi,r,sub hr,d,gi,f _ hi,gr,f _ hr⟩ h
    (fun e => away inter bc.1 bj (e.symm ▸ ac.1)) ne stars

end Rainbow.Hinge
