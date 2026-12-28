import Rainbow.Start

namespace Rainbow.Hinge
open Finset Canopy Defect
variable {V W C : Type*} [DecidableEq W] {c : V → V → C} {d : ℕ} {x y z w : V}
  {b j a t i u : W} {G : W → W → Prop} {S T L P : Finset W}

lemma addStep [Fintype C] (sc : ∀ x y, c x y = c y x)
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : Draw c d x y z G b j a S T) (fresh : u ∉ S)
    (sz : (insert u S).card^2 ≤ d)
    (mode : (L = T ∧ ∀ v ∈ S, G v u → v = b ∨ v = j) ∨
      (L = insert u T ∧ ∃ r ∈ T, ∀ v ∈ S, G v u → v = a ∨ v = r))
    (book : L = T → Deep c d x 1 y) : Draw c d x y z G b j a (insert u S) L := by
  classical
  obtain ⟨bs,js,as',sub,f,fit,fb,fj,fa,deep⟩ := h
  let F := (S ×ˢ S).image (fun e => c (f e.1) (f e.2))
  rw [card_insert_of_not_mem fresh] at sz
  have pos : S.card < d := by nlinarith
  have cap : F.card ≤ d := card_image_le.trans (by rw [card_product];nlinarith)
  have mem (v) (hv : v ∈ S) (r) (hr : r ∈ S) : c (f v) (f r) ∈ F :=
    mem_image_of_mem (fun e => c (f e.1) (f e.2)) (mem_product.mpr ⟨hv,hr⟩ : (v,r) ∈ S ×ˢ S)
  let m := d-(S.card+1)
  have eq : d-S.card = m+1 := by unfold m; omega
  simp only [eq] at deep
  have pick : ∃ l ∈ S, ∃ r ∈ S, (∀ v ∈ S, G v u → v=l ∨ v=r) ∧
      ∃ v, c (f l) v ≠ c (f r) v ∧ c (f l) v ∉ F ∧ c (f r) v ∉ F ∧
      (L = T ∨ (L = insert u T ∧ Deep c d z m v)) := by
    rcases mode with ⟨e,k⟩|⟨e,r,hr,k⟩
    · obtain ⟨v,_,_,dif,p,q⟩ := (book e).2 F cap
      refine ⟨b,bs,j,js,k,v,?_⟩
      rw [fb,fj]
      exact ⟨dif,p,q,.inl e⟩
    obtain ⟨v,g,_,dif,p,q⟩ := (deep _ hr).2 F cap
    refine ⟨a,as',r,sub hr,k,v,?_⟩
    rw [fa]
    exact ⟨dif,p,q,.inr ⟨e,g⟩⟩
  obtain ⟨l,hl,r,hr,only',v,dif,p,q,which⟩ := pick
  let g := Function.update f u v
  have same (i) (hi : i ∈ S) : g i = f i :=
    Function.update_of_ne (show i ≠ u from fun e => fresh (e ▸ hi)) _ _
  have gu : g u = v := Function.update_self ..
  refine ⟨mem_insert_of_mem bs,mem_insert_of_mem js,mem_insert_of_mem as',?_,
    g,?_,(same _ bs).trans fb,(same _ js).trans fj,(same _ as').trans fa,?_⟩
  · rcases which with rfl|⟨rfl,_⟩
    · exact sub.trans (subset_insert ..)
    exact insert_subset (mem_insert_self ..) (sub.trans (subset_insert ..))
  · apply fresh_step sc sym loop fit same
    · intro i hi e
      exact p (by rw [← gu,e];exact mem _ hl _ hi)
    · intro i hi gi s hs t ht
      rw [gu]
      rcases only' i hi gi with rfl|rfl
      · exact fun e => p (e.symm ▸ mem _ hs _ ht)
      exact fun e => q (e.symm ▸ mem _ hs _ ht)
    intro i hi gi j' hj gj
    rw [gu]
    rcases only' i hi gi with rfl|rfl <;> rcases only' j' hj gj with rfl|rfl <;>
      first | exact fun _ => rfl | exact fun e => (dif e).elim | exact fun e => (dif e.symm).elim
  intro i hi
  rw [card_insert_of_not_mem fresh]
  have old (r) (hr : r ∈ T) : Deep c d z m (g r) := by
    rw [same _ (sub hr)]
    exact descend (deep _ hr)
  rcases which with rfl|⟨rfl,hv⟩
  · exact old _ hi
  rcases mem_insert.mp hi with rfl|hi
  · rwa [gu]
  exact old _ hi

end Rainbow.Hinge
