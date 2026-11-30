import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ScoreTable
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Asymmetric
namespace Cached8101.Cross
open ScoreTable
attribute [local irreducible] near
set_option maxHeartbeats 850000
structure Receipt (s : S) (k u z x y w : Nat) : Prop where
  tags : s.t=k
  cleanTags : k≤s.a+x
  cleanOthers : u≤s.b+w
  tagCost : s.z≤z
  otherCost : s.y≤y
theorem paletteReceipt {n k r d u : Nat} {A T B M} (D : Palette n A T B M) (Q : Table k r d u)
    (range : n=2 ∨ n=3 ∨ n=4) (tags : T.card=k) (others : (A \ T).card=u)
    (budget : edges A M≤13) (row : ∀q∈A,degree B q≤r) (col : ∀m∈B,degree A m≤d) :
    ∃s∈Q.get n,Receipt s k u (edges T M) (edges T (B \ M)) (edges (A \ T) M) (edges (A \ T) (B \ M)) := by
  let X:=clearOf T (B \ M)
  let Y:=clearOf (A \ T) (B \ M)
  let G (i : Fin n):=box (D.t i).card (D.a i).card (D.b i).card
  let F:=ScoreTable.total G
  have hs (i : Fin n) : allowed k r d u (G i) := by
    have le:=(D.block i).asymmetric ((Finset.filter_subset _ _).trans D.tagA)
      ((Finset.filter_subset _ _).trans (Finset.sdiff_subset : A \ T⊆A))
      (fun x xm => (Packing.degreeMono D.tagB x).trans (row x xm)) (fun y ym => col y (D.tagB ym))
    have tc:=Finset.card_le_card (Finset.filter_subset _ _ : D.t i⊆T)
    have yc:=Finset.card_le_card ((D.bSub i).trans (Finset.filter_subset _ _ : D.u i⊆A \ T))
    exact ⟨tc.trans tags.le,le.sub,yc.trans others.le,le.tags,le.extra,le.missing,le.all,rfl,rfl⟩
  have ts : F.t=k:=(fiberCard T D.lab).trans tags
  have xs : F.a=X.card:=fiberCard X D.lab
  have ys : F.b=Y.card:=fiberCard Y D.lab
  have za : F.z≤edges T M := by
    have ub:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (D.block i).tightCost.1)
    exact ub.trans ((fiberEdges X M D.lab).le.trans (edgesMono Finset.sdiff_subset (Finset.Subset.refl _)))
  have yu : F.y≤edges (A \ T) M := by
    have ub:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (D.block i).tightCost.2)
    exact ub.trans ((fiberEdges Y M D.lab).le.trans (edgesMono Finset.sdiff_subset (Finset.Subset.refl _)))
  have split:=splitShore D.tagA M
  obtain ⟨s,sm,h⟩:=reduce Q G hs range (show okay k true F from ⟨ts.le,fun _ => ts,by omega⟩)
  have ht:=missedCost T (B \ M); have hu:=missedCost (A \ T) (B \ M)
  change T.card≤X.card+_ at ht; change (A \ T).card≤Y.card+_ at hu
  change dom s F at h
  exact ⟨s,sm,h.1.trans ts,by have g:=h.2.1; omega,by have g:=h.2.2.1; omega,h.2.2.2.1.trans za,h.2.2.2.2.trans yu⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.paletteReceipt
