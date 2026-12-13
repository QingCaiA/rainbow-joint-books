import Rainbow.Test
import Rainbow.Hook

namespace Rainbow.Hinge
open Finset Graph Defect Cone Overlap
variable {W : Type*} [DecidableEq W] {G : W → W → Prop}
  {A B X : Finset W} {j a b : W} {k : ℕ}

variable {V C : Type*} [Fintype C] {c : V → V → C} {d : ℕ} {x y z w : V}

lemma apartPages (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (bc : Centre B G b) (bj : b ≠ j) (fb : Leaves G (B.erase j))
    {v u : W} (hv : v ∈ (B.erase j).erase b) (hu : u ∈ (B.erase j).erase b) :
    ¬ G v u := by
  obtain ⟨vb,m⟩ := mem_erase.mp hv
  obtain ⟨ub,n⟩ := mem_erase.mp hu
  have bv := bc.2 _ (mem_erase.mp m).2 vb
  have bu := bc.2 _ (mem_erase.mp n).2 ub
  intro g
  obtain ⟨t,ht,one⟩ := fb {b,v,u}
    (insert_subset (mem_erase.mpr ⟨bj,bc.1⟩) (insert_subset m (singleton_subset_iff.mpr n))) ⟨b,by simp⟩
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact loop _ ((one _ (by simp) _ (by simp) bv bu) ▸ g)
  · exact ub (one _ (by simp) _ (by simp) g (sym _ _ bv))
  exact vb (one _ (by simp) _ (by simp) (sym _ _ g) (sym _ _ bu))

theorem arm_copy (sc : ∀ x y, c x y = c y x)
    (sym : ∀ u v, G u v → G v u) (loop : ∀ u, ¬ G u u)
    (inter : A ∩ B = {j}) (sep : ∀ u ∈ A.erase j, ∀ v ∈ B.erase j, ¬ G u v)
    (ha : 3 ≤ A.card) (p : Arm G A B j)
    (seed : Seed c d x y z w) (hd : 3 ≤ d) (sz : (A ∪ B).card^2 ≤ d) :
    Graph.Copy c (A ∪ B) G := by
  obtain ⟨a,b,ac,aj,fa,jc,bc,bj,fb,kind⟩ := p
  have ja := (meet inter).1
  have aa := mem_erase.mpr ⟨aj,ac.1⟩
  have bb := mem_erase.mpr ⟨bj,bc.1⟩
  have out := away inter bc.1 bj
  have ba : b ≠ a := fun e => out (e.symm ▸ ac.1)
  have ab := sep a aa b bb
  let P := (B.erase j).erase b
  have page (u) (hu : u ∈ P) : u ≠ b ∧ u ∈ B.erase j := mem_erase.mp hu
  rcases kind with n|tip
  · have num : P.card = 1 := by
      have := card_erase_add_one jc.1
      have q : P.card+1 = (B.erase j).card := card_erase_add_one bb
      omega
    obtain ⟨t,ht⟩ := card_eq_one.mp num
    have pt : t ∈ P := by rw [ht];simp
    obtain ⟨tb,tm⟩ := page _ pt
    have ot := away inter (mem_erase.mp tm).2 (mem_erase.mp tm).1
    have eq : insert a (insert t (insert b (A.erase a))) = A ∪ B := by
      have d' : B = insert j (insert b {t}) := by
        rw [← ht,show insert b P = B.erase j from insert_erase bb,insert_erase jc.1]
      rw [insert_comm a t,insert_comm a b,insert_erase ac.1,d']
      ext u
      simp only [mem_insert,mem_union,mem_singleton]
      by_cases e : u = j
      · subst u; simp [ja]
      tauto
    obtain ⟨r,s,u,g⟩ := toHook hd seed
    have f := hookDraw (b:=a) (a:=b) (j:=t) (t:=j) sc sym loop g
      (fun e => ot (e ▸ ac.1)) ba.symm tb (fun e => ab (sym _ _ e)) (sep _ aa _ tm)
      (L:=A.erase a) (fun i hi => by
        obtain ⟨ia,m⟩ := mem_erase.mp hi
        refine ⟨ia,fun e => ot (e ▸ m),fun e => out (e ▸ m),?_⟩
        intro ij
        constructor
        · intro e
          exact sep _ (mem_erase.mpr ⟨ij,m⟩) _ tm (sym _ _ e)
        intro e
        exact sep _ (mem_erase.mpr ⟨ij,m⟩) _ bb (sym _ _ e))
      fa (mem_erase.mpr ⟨aj.symm,ja⟩) (by rw [eq];exact sz)
    rw [eq] at f
    obtain ⟨_,_,_,_,f',ok,_⟩ := f
    exact ⟨f',ok⟩
  let L := (A.erase a).erase j
  have sub : L ⊆ A.erase j := fun i hi => mem_erase.mpr
    ⟨(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).2⟩
  have ne : L.Nonempty := by
    have := card_erase_add_one ac.1
    have t : L.card+1 = (A.erase a).card := card_erase_add_one (mem_erase.mpr ⟨aj.symm,ja⟩)
    exact card_pos.mp (by omega)
  have ex : ∃ t ∈ L, ∀ u ∈ L, G j u → u = t := by
    by_cases h : ∃ t ∈ L, G j t
    · obtain ⟨t,ht,g⟩ := h
      exact ⟨t,ht,fun u hu e => tip _ (mem_erase.mp hu).2 _ (mem_erase.mp ht).2 e g⟩
    obtain ⟨t,ht⟩ := ne
    exact ⟨t,ht,fun u hu e => (h ⟨u,hu,e⟩).elim⟩
  obtain ⟨t,ht,one⟩ := ex
  have eq : insert b (insert j (insert a L)) = insert b A := by
    rw [insert_comm j a,show insert j L = A.erase a from insert_erase (mem_erase.mpr ⟨aj.symm,ja⟩),
      insert_erase ac.1]
  have eq' : insert b A ∪ P = A ∪ B := by
    rw [insert_union,← union_insert,show insert b P = B.erase j from insert_erase bb]
    exact Subset.antisymm (union_subset_union_right (erase_subset ..)) (union_subset
      subset_union_left (fun i hi => by
        by_cases e : i = j
        · exact mem_union_left _ (e.symm ▸ ja)
        exact mem_union_right _ (mem_erase.mpr ⟨e,hi⟩)))
  rw [← eq'] at sz ⊢
  have dr := coneDraw sc sym loop seed bj ba aj.symm ab (L:=L)
    (fun u hu => by
      obtain ⟨uj,m⟩ := mem_erase.mp hu
      obtain ⟨ua,uA⟩ := mem_erase.mp m
      exact ⟨fun e => out (e ▸ uA),uj,ua,fun g => sep _ (sub hu) _ bb (sym _ _ g)⟩)
    (fun U h => fa _ (h.trans (erase_subset ..))) ht one (by
      rw [eq]; exact (Nat.pow_le_pow_left (card_le_card subset_union_left) _).trans sz)
  rw [eq] at dr
  have final' := bookDraw sc sym loop seed dr (P:=P)
    (fun u hu e => (away inter (mem_erase.mp (page _ hu).2).2 (mem_erase.mp (page _ hu).2).1)
      ((mem_insert.mp e).resolve_left (page _ hu).1))
    (fun u hu v hv g => by
      rcases mem_union.mp hv with m|m
      · rcases mem_insert.mp m with e|e
        · exact .inl e
        exact .inr (of_not_not fun no => sep _ (mem_erase.mpr ⟨no,e⟩) _ (page _ hu).2 g)
      exact (apartPages sym loop bc bj fb m hu g).elim) sz
  obtain ⟨_,_,_,_,f,ok,_⟩ := final'
  exact ⟨f,ok⟩

end Rainbow.Hinge
