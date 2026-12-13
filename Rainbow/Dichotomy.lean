import Rainbow.Join
import Rainbow.ForceSeed

namespace Rainbow.Hinge
open Finset Graph Defect Cone Overlap
variable {W : Type*} [DecidableEq W] {G : W → W → Prop}
  {A B X : Finset W} {j a b : W} {k : ℕ}

open Filter

def JointGap (G : W → W → Prop) (X : Finset W) :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal X G k n} N ∧
      jointRate k < (L:ℝ)*N ∧ (N:ℝ) ≤ 801*scale k

omit [DecidableEq W] in
theorem weaken (g : JointGap G X) : Gap G X := by
  obtain ⟨L,p,h⟩ := g
  refine ⟨L,p,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k hk pk
  obtain ⟨n,least,l,u⟩ := hk
  refine ⟨n,least,lt_of_le_of_lt ?_ l,u⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pk) (by norm_num)

theorem arm_gap (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (inter : A ∩ B = {j}) (sep : ∀ u ∈ A.erase j, ∀ v ∈ B.erase j, ¬ G u v)
    (ha : 3 ≤ A.card) (p : Arm G A B j)
    (cy : HasCycle G (A ∪ B)) : JointGap G (A ∪ B) := by
  classical
  let d := (A ∪ B).card^2+3
  obtain ⟨L,pos,h⟩ := force_seed d (by unfold d;omega)
  refine ⟨L,pos,?_⟩
  filter_upwards [h,Defect.cycle_bound cy,scale_large.eventually (eventually_ge_atTop 1)] with k hk u hs
  have hex : ∃ n, Graph.Universal (A ∪ B) G k n := ⟨_,u⟩
  refine ⟨Nat.find hex,Nat.isLeast_find hex,?_,?_⟩
  · obtain ⟨n,lo,w,ws,_,all⟩ := hk
    have big : n < Nat.find hex := by
      by_contra! low
      obtain ⟨c,s,m,no⟩ := Nat.find_spec hex n low w ws
      obtain ⟨_,_,_,_,seed⟩ := all c ⟨s,m⟩
      exact no (arm_copy s sym loop inter sep ha p seed (by unfold d;omega) (by unfold d;omega))
    exact lo.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast big) (by positivity))
  have hn : (Nat.find hex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' hex u)
  have g := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
  linarith only [hn,g,hs]

variable [DecidableRel G]

theorem necessary (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (inter : A ∩ B = {j}) (sep : ∀ u ∈ A.erase j, ∀ v ∈ B.erase j, ¬ G u v)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6)
    (hk : 1 ≤ k) (bad : ¬ Graph.Universal (A ∪ B) G k (8*k)) : Test G A B j := by
  have stars := star_test sym loop hk bad
  obtain ⟨_,_,_,slot⟩ := together hk bad
  rcases block_inverse sym loop subset_union_left subset_union_right inter ha hb da db hk bad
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

/-- Classification of two dense parts meeting at one point. The predicate
in the mixed case is expressed entirely in terms of vertices of the input. -/
theorem dichotomy (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (inter : A ∩ B = {j}) (sep : ∀ u ∈ A.erase j, ∀ v ∈ B.erase j, ¬ G u v)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6) :
    Decides G (A ∪ B) (Test G A B j) ∧
    (¬ Test G A B j → ∀ k : ℕ, 1 ≤ k → Graph.Universal (A ∪ B) G k (8*k)) ∧
    (Arm G A B j ∨ Arm G B A j → JointGap G (A ∪ B)) := by
  have dense := glue_dense sym loop inter sep da db
  have n := (glue_count sym loop inter sep).2
  have cy := dense_cycle sym loop (card_pos.mp (by omega : 0 < (A ∪ B).card)) (by omega)
  have neg (no : ¬ Test G A B j) (k : ℕ) (hk : 1 ≤ k) : Graph.Universal (A ∪ B) G k (8*k) :=
    of_not_not (fun bad => no (necessary sym loop inter sep ha hb da db hk bad))
  have alt : Arm G A B j ∨ Arm G B A j → JointGap G (A ∪ B) := by
    rintro (l|r)
    · exact arm_gap sym loop inter sep ha l cy
    rw [union_comm] at cy ⊢
    exact arm_gap sym loop ((inter_comm B A).trans inter)
      (fun u hu v hv e => sep _ hv _ hu (sym _ _ e)) hb r cy
  refine ⟨derives ?_ (fun no => start_linear loop (neg no)),neg,alt⟩
  rintro (f|a)
  · exact apex_gap sym loop ⟨j,mem_union_left _ (meet inter).1,f⟩ cy
  exact weaken (alt a)

end Rainbow.Hinge
