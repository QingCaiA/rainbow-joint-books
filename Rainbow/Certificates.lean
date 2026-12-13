import Rainbow.Dichotomy
namespace Rainbow.Hinge
open Finset Graph Defect Cone Overlap
variable {W : Type*} [DecidableEq W] {G : W → W → Prop}
  {A B X : Finset W} {j a b : W} {k : ℕ}

open Filter

variable [DecidableRel G]

private theorem combine (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (u : A ⊆ X) (v : B ⊆ X) (inter : A ∩ B = {j})
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6)
    (h1 : ∃ r M, Back X G r M) (h2 : ∃ s r, Joint.Slot X G s r) :
    (Centre A G j ∧ Centre B G j ∧ Leaves G (A.erase j) ∧ Leaves G (B.erase j)) ∨
    Mixed G A B j := by
  obtain ⟨l,M,h⟩ := h1
  obtain ⟨_,_,p⟩ := h2
  obtain ⟨ca,cb⟩ := mem_inter.mp (by rw [inter];simp : j ∈ A ∩ B)
  by_cases both : Centre A G j ∧ Centre B G j
  · exact .inl ⟨both.1,both.2,centre_leaves sym loop p u both.1,centre_leaves sym loop p v both.2⟩
  refine .inr ⟨?_,both,(glue_slot sym loop p u v ca cb ha hb da db).resolve_left both⟩
  obtain ⟨a,h1⟩ := highest sym loop h u ha da
  obtain ⟨b,h2⟩ := highest sym loop h v hb db
  by_contra! no
  have x : j ≠ a := fun e => no.1 (e.symm ▸ h1.1)
  have y : j ≠ b := fun e => no.2 (e.symm ▸ h2.1)
  have eq := identify sym u v h1 h2 ca cb x y
  have mem : a ∈ A ∩ B := mem_inter.mpr ⟨h1.1.1,eq.symm ▸ h2.1.1⟩
  rw [inter] at mem
  exact x (mem_singleton.mp mem).symm

theorem sufficient_orders (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (inter : A ∩ B = {j}) (sep : ∀ u ∈ A.erase j, ∀ v ∈ B.erase j, ¬ G u v)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6)
    (h1 : ∃ r M, Back (A ∪ B) G r M) (h2 : ∃ s r, Joint.Slot (A ∪ B) G s r)
    (stars : Stars G (A ∪ B)) : Test G A B j := by
  obtain ⟨s,r,slot⟩ := h2
  rcases combine sym loop subset_union_left subset_union_right inter ha hb da db h1 ⟨s,r,slot⟩
    with ⟨_,_,f,g⟩|⟨left,ne,⟨a,ca,aj⟩,⟨b,cb,bj⟩⟩
  · exact .inl (glue_leaves sep f g)
  right
  rcases left with l|r
  · right
    exact arm_of_stars sym loop ((inter_comm B A).trans inter) ha db (fun h => ne ⟨l,h⟩)
      l cb bj ca aj (centre_leaves sym loop slot subset_union_right cb)
      (centre_leaves sym loop slot subset_union_left l) (by rw [union_comm];exact stars)
  left
  exact arm_of_stars sym loop inter hb da (fun h => ne ⟨h,r⟩) r ca aj cb bj
    (centre_leaves sym loop slot subset_union_left ca)
    (centre_leaves sym loop slot subset_union_right r) stars

theorem three_tests (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (inter : A ∩ B = {j}) (sep : ∀ u ∈ A.erase j, ∀ v ∈ B.erase j, ¬ G u v)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6) :
    Superlinear G (A ∪ B) ↔
      (∃ r M, Back (A ∪ B) G r M) ∧ (∃ s r, Joint.Slot (A ∪ B) G s r) ∧ Stars G (A ∪ B) := by
  constructor
  · intro h
    obtain ⟨k,⟨N,least,hi⟩,pk⟩ := ((h 8).and (eventually_ge_atTop 1)).exists
    have bad : ¬ Graph.Universal (A ∪ B) G k (8*k) := fun ok => not_le_of_gt hi (least.2 ok)
    have both := together pk bad
    exact ⟨both.1,both.2,star_test sym loop pk bad⟩
  rintro ⟨l,r,t⟩
  exact (dichotomy sym loop inter sep ha hb da db).1.2.1.mpr
    (sufficient_orders sym loop inter sep ha hb da db l r t)

end Rainbow.Hinge
