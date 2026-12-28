import Rainbow.FiveFrame
import Rainbow.A3Result

namespace Rainbow.Five
open Book Finset Hinge Overlap
open Overlap.Example (V X)
open Nine (C)

variable {U H K : Type*} {c : U → U → K} {p : U → K}

set_option maxHeartbeats 1500000 in
theorem avoid (h : Frame c p) (J : K) : ¬ Graph.Copy (joinH (H:=H) c p J) X C := by
  let d := joinH (H:=H) c p J
  rintro ⟨f,_,g⟩
  have mem (i : V) : i ∈ X := by rw [A3.original.1]; exact mem_univ _
  have diff (x y z w : V) (a : C x y) (b : C z w)
      (e : ¬ ((x=z ∧ y=w) ∨ (x=w ∧ y=z))) :
      d (f x) (f y) ≠ d (f z) (f w) :=
    fun i => e (g _ (mem _) _ (mem _) a _ (mem _) _ (mem _) b i)
  have distinct (x y z w : V) (a : C x y) (b : C x z) (i : C y z) (j : C x w) (k : C y w)
      (o : x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) :
      Duo d (f x) (f y) (f z) (f w) := by
    obtain ⟨xy,xz,yz,xw,yw,zw⟩ := o
    refine ⟨⟨diff _ _ _ _ b a ?_,diff _ _ _ _ i a ?_,diff _ _ _ _ b i ?_⟩,
      ⟨diff _ _ _ _ j a ?_,diff _ _ _ _ k a ?_,diff _ _ _ _ j k ?_⟩,
      ⟨diff _ _ _ _ j b ?_,diff _ _ _ _ k b ?_⟩,
      ⟨diff _ _ _ _ j i ?_,diff _ _ _ _ k i ?_⟩⟩
    all_goals simp [xy,xz,yz,xw,yw,zw,Ne.symm xy,Ne.symm xz,Ne.symm yz,Ne.symm xw,Ne.symm yw,Ne.symm zw]
  have pair (x y z w : V) (ok : C x y ∧ C x z ∧ C y z ∧ C x w ∧ C y w ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) :
      Duo d (f x) (f y) (f z) (f w) :=
    distinct x y z w ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2
  have nz := noHubPage h (pair 6 2 8 1 (by decide))
  have nw := noHubPage h (pair 6 2 1 8 (by decide))
  have nl := noHubPage h (pair 6 1 0 2 (by decide))
  have nb := noHubPage h (pair 6 1 2 0 (by decide))
  have hv := (spine h (pair 7 8 3 4 (by decide)) (pair 7 8 4 5 (by decide))
    (pair 7 8 5 3 (by decide))).resolve_right nz
  have na : ¬ Hub (f 6) := fun a => diff 8 6 8 7 (by decide) (by decide) (by decide)
    (fixedHub (f 8) a hv)
  have path : Run d (f 6) (f 2) (f 8) (f 1) (f 0) := by
    refine ⟨pair 6 2 8 1 (by decide),.inl ⟨pair 6 1 2 0 (by decide),⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
    · exact diff 6 0 6 8 (by decide) (by decide) (by decide)
    · exact diff 1 0 6 8 (by decide) (by decide) (by decide)
    · exact diff 6 0 2 8 (by decide) (by decide) (by decide)
    exact diff 1 0 2 8 (by decide) (by decide) (by decide)
  rcases leafHit h path na nb nz nw nl hv with e|e
  · exact diff 6 8 8 7 (by decide) (by decide) (by decide) e
  exact diff 2 8 8 7 (by decide) (by decide) (by decide) e

end Rainbow.Five
