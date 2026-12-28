import Rainbow.Grow
import Rainbow.ReturnCut

namespace Rainbow.Hinge
open Finset Canopy Defect
variable {V W C : Type*} [DecidableEq W] {c : V → V → C} {d : ℕ} {x y z w : V}
  {b j a t i u : W} {G : W → W → Prop} {S T L P : Finset W}

open Graph

-- Local copy of the protected-leaf lemma of Overlap.ReturnCut.
/-- If the leaf supplied by the definition is the protected vertex,
remove it and protect its sole neighbour instead. -/
lemma spare_leaf (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i) (forest : Leaves G S)
    (other : ∃ i ∈ S, i ≠ b) :
    ∃ i ∈ S, i ≠ b ∧ ∀ j ∈ S, ∀ k ∈ S, G i j → G i k → j = k := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    obtain ⟨w,hw,dw⟩ := other
    obtain ⟨x,hx,one⟩ := forest S Subset.rfl ⟨w,hw⟩
    by_cases d : x = b
    · subst x
      let T := S.erase b
      have sub : T ⊆ S := erase_subset ..
      have tw : w ∈ T := mem_erase.mpr ⟨dw,hw⟩
      have rest : Leaves G T := fun U p => forest U (p.trans sub)
      by_cases e : ∃ p ∈ T, G b p
      · obtain ⟨p,hp,bp⟩ := e
        by_cases another : ∃ q ∈ T, q ≠ p
        · obtain ⟨v,hv,dv,leaf⟩ := ih T (erase_ssubset hx) rest another
          have keep (i) (hi : i ∈ S) (vi : G v i) : i ∈ T := by
            refine mem_erase.mpr ⟨?_,hi⟩
            rintro rfl
            exact dv (one _ (sub hv) _ (sub hp) (sym _ _ vi) bp)
          exact ⟨v,sub hv,(mem_erase.mp hv).1,fun i hi j hj g h =>
            leaf i (keep i hi g) j (keep j hj h) g h⟩
        refine ⟨p,sub hp,(mem_erase.mp hp).1,?_⟩
        intro i hi j hj pi pj
        have h (u) (hu : u ∈ S) : u = b ∨ u = p := by
          by_cases k : u = b
          · exact .inl k
          exact .inr (of_not_not fun l => another ⟨u,mem_erase.mpr ⟨k,hu⟩,l⟩)
        rcases h i hi with rfl|rfl <;> rcases h j hj with rfl|rfl
        · rfl
        · exact (loop _ pj).elim
        · exact (loop _ pi).elim
        · rfl
      obtain ⟨v,hv,leaf⟩ := rest T Subset.rfl ⟨w,tw⟩
      have keep (i) (hi : i ∈ S) (vi : G v i) : i ∈ T := by
        refine mem_erase.mpr ⟨?_,hi⟩
        rintro rfl
        exact e ⟨v,hv,sym _ _ vi⟩
      exact ⟨v,sub hv,(mem_erase.mp hv).1,fun i hi j hj g h =>
        leaf i (keep i hi g) j (keep j hj h) g h⟩
    exact ⟨x,hx,d,one⟩



variable [Fintype C]

theorem coneDraw (sc : ∀ x y, c x y = c y x)
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : Seed c d x y z w)
    (bj : b ≠ j) (ba : b ≠ a) (ja : j ≠ a) (ab : ¬ G a b)
    (free : ∀ u ∈ L, u ≠ b ∧ u ≠ j ∧ u ≠ a ∧ ¬ G b u)
    (tree : Leaves G L) (tl : t ∈ L) (only : ∀ u ∈ L, G j u → u = t)
    (sz : (insert b (insert j (insert a L))).card^2 ≤ d) :
    Draw c d x y z G b j a (insert b (insert j (insert a L))) L := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases ex : ∃ u ∈ L, u ≠ t
    · obtain ⟨u,hu,ne,one⟩ := spare_leaf sym loop tree ex
      let T := L.erase u
      let S := insert b (insert j (insert a T))
      obtain ⟨ub,uj,ua,no⟩ := free u hu
      have eq : insert u S = insert b (insert j (insert a L)) := by
        unfold S T
        rw [insert_comm u b,insert_comm u j,insert_comm u a,insert_erase hu]
      have st : T ⊆ L := erase_subset ..
      have tt : t ∈ T := mem_erase.mpr ⟨ne.symm,tl⟩
      rw [← eq] at sz ⊢
      have old : Draw c d x y z G b j a S T := ih T (erase_ssubset hu)
        (fun v hv => free _ (st hv)) (fun _ g => tree _ (g.trans st)) tt
        (fun v hv => only _ (st hv)) ((Nat.pow_le_pow_left (card_le_card (subset_insert ..)) _).trans sz)
      refine addStep sc sym loop old (by simp [S,T,ub,uj,ua]) sz (.inr ⟨(insert_erase hu).symm,?_⟩) (fun _ => h.book)
      have cases' (v) (hv : v ∈ S) (g : G v u) : v = a ∨ v ∈ T := by
        simp only [S,mem_insert] at hv
        rcases hv with rfl|rfl|m
        · exact (no g).elim
        · exact (ne (only _ hu g)).elim
        exact m
      by_cases meet : ∃ v ∈ T, G v u
      · obtain ⟨v,hv,g⟩ := meet
        exact ⟨v,hv,fun i hi e => (cases' _ hi e).imp_right
          (fun it => one _ (st it) _ (st hv) (sym _ _ e) (sym _ _ g))⟩
      exact ⟨t,tt,fun v hv g => .inl ((cases' _ hv g).resolve_right fun l => meet ⟨v,l,g⟩)⟩
    have eq : L = {t} := Subset.antisymm
      (fun u hu => mem_singleton.mpr (of_not_not (fun e => ex ⟨u,hu,e⟩))) (singleton_subset_iff.mpr tl)
    obtain ⟨tb,tj,ta,n⟩ := free _ tl
    rw [eq]
    exact start sc sym loop h bj ba ja tb tj ta ab n

theorem bookDraw (sc : ∀ x y, c x y = c y x)
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : Seed c d x y z w) (old : Draw c d x y z G b j a S T)
    (fresh : ∀ u ∈ P, u ∉ S)
    (only : ∀ u ∈ P, ∀ v ∈ S ∪ P, G v u → v = b ∨ v = j)
    (sz : (S ∪ P).card^2 ≤ d) : Draw c d x y z G b j a (S ∪ P) T := by
  induction P using Finset.induction_on with
  | empty => simpa using old
  | @insert u P hu ih =>
    have sub : S ∪ P ⊆ S ∪ insert u P := union_subset_union_right (subset_insert ..)
    have small := ih (fun i hi => fresh _ (mem_insert_of_mem hi))
      (fun i hi v hv => only _ (mem_insert_of_mem hi) _ (sub hv))
      ((Nat.pow_le_pow_left (card_le_card sub) _).trans sz)
    rw [union_insert] at sz ⊢
    exact addStep sc sym loop small (by simp [fresh _ (mem_insert_self ..),hu]) sz
      (.inl ⟨rfl,fun _ hv => only _ (mem_insert_self ..) _ (sub hv)⟩) (fun _ => h.book)

end Rainbow.Hinge
