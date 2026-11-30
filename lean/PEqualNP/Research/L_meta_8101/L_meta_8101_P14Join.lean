import PEqualNP.Research.L_meta_8101.L_meta_8101_P14PairNumeric
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14SideRules
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FastGuard
namespace Cached8101.Cross.Hall
attribute [local instance 2800] fastTest Finset.decidableDforallFinset Finset.decidableExistsAndFinset
theorem noPair {E:Rel} {u y:Nat} {L R:List Entry} {Z O:Finset I}
    (uCap:u<1024) (yCap:y<1024)
    (left:SideRules E (mask u) (mask y) Z O) (right:SideRules (fun i j=>E j i) (mask y) (mask u) O Z)
    (zm:Z⊆Finset.univ\mask u) (om:O⊆Finset.univ\mask y) (nz:Z.Nonempty) (no:O.Nonempty)
    (lg:Guard E (mask y) L) (rg:Guard (fun i j=>E j i) (mask u) R)
    (cost:6≤cross E (Finset.univ\mask u) (Finset.univ\mask y)) (test:checkPair E L R u y):False:=by
  have allL (j) (jm:j∈O):allows L u j=true:=entryOf lg (om jm) uCap (left.anchor j jm).1 (left.anchor j jm).2
  have allR (i) (im:i∈Z):allows R y i=true:=entryOf rg (zm im) yCap (right.anchor i im).1 (right.anchor i im).2
  obtain ⟨i,im⟩:=nz;obtain ⟨j,jm⟩:=no
  have l:=touches_of_allows (allL j jm); have r:=touches_of_allows (allR i im)
  unfold checkPair at test
  simp only [l,r,Bool.and_true,ite_true] at test
  exact (test cost) (left.inactive _ (fun p pm=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,allR p pm⟩))

theorem crossView {A B E} (Vw:View A B E) {P Q:Finset V} (pa:P⊆A) (qb:Q⊆B):
    cross E (pre Vw.p P) (pre Vw.l Q)=edges P Q:=by
  have deg (j:I):((pre Vw.p P).filter fun i=>E i j).card=degree P (Vw.l j):=by
    have eq:((pre Vw.p P).filter fun i=>E i j)=pre Vw.p (P.filter fun x=>x∈near (Vw.l j)):=by
      ext i;simp only [Finset.mem_filter,inPre,Vw.edges]
    exact eq ▸ cardPre Vw.pi Vw.points ((Finset.filter_subset _ _).trans pa)
  unfold cross edges
  rw [Finset.sum_congr rfl (fun j _=>deg j)]
  calc
    _ = ∑v∈(pre Vw.l Q).image Vw.l,degree P v := (Finset.sum_image Vw.li.injOn).symm
    _ = _ := by rw [imagePre Vw.lines qb]
def Window (E:Rel):Prop:=∃U Y Z O:Finset I,
  U.card=3 ∧ Y.card=3 ∧ Z.Nonempty ∧ O.Nonempty ∧ Z⊆Finset.univ\U ∧ O⊆Finset.univ\Y ∧
  6≤cross E (Finset.univ\U) (Finset.univ\Y) ∧ SideRules E U Y Z O ∧ SideRules (fun i j=>E j i) Y U O Z
theorem windowTest {E:Rel} {left right:Fin 120→List Entry}
    (ltab:∀i,Guard E (mask (m3 i)) (left i)) (rtab:∀i,Guard (fun p q=>E q p) (mask (m3 i)) (right i))
    (reject:∀i j,checkPair E (left j) (right i) (m3 i) (m3 j)):¬Window E:=by
  rintro ⟨U,Y,Z,O,uc,yc,nz,no,zm,om,cost,lr,rr⟩
  obtain ⟨i,rfl⟩:=listed3 U uc;obtain ⟨j,rfl⟩:=listed3 Y yc
  exact noPair (m3bound i) (m3bound j) lr rr zm om nz no (ltab j) (rtab i) cost (reject i j)
end Cached8101.Cross.Hall
#print axioms Cached8101.Cross.Hall.noPair
