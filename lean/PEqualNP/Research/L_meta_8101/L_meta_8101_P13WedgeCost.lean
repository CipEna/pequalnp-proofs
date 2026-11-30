import PEqualNP.Research.L_meta_8101.L_meta_8101_P12TriangleCost
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7EvenCrossings
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1800000
theorem threeNeighbor {c A B} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) {u y} (um:u∈A) (d:degree B u=3)
    (ym:y∈B) (inc:u∈near y): 2≤degree A y:=by
  have sz:=Finset.card_erase_add_one um
  have rem:=Finset.sum_erase_add A (degree B) um
  change edges B (A.erase u)+degree B u=edges B A at rem
  rw [symmetric B A,symmetric B (A.erase u)] at rem
  have nz:=(twelvePencils (A:=A.erase u) ((Finset.erase_subset _ _).trans ap) bp (by omega) bb (by omega)).1 y (bp ym)
  have row: ((A.erase u).filter fun p=>p∈near y)=(A.filter fun p=>p∈near y).erase u:=by ext p;simp [and_assoc,and_left_comm,and_comm]
  have drop:=Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨um,inc⟩ : u∈A.filter fun p=>p∈near y)
  unfold degree at nz ⊢
  rw [row] at nz
  omega

theorem TriangleFrame.openWedge {c P L A B} (F:TriangleFrame c P L)
    (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (pa:P⊆A)
    (aa:A.card=10) (bb:B.card=10) (sides:2≤(B∩L).card) (four:edges P B=4):16≤edges A B:=by
  classical
  let E:=exterior P c;let Z:=B∩E;let Y:=E\Z;let X:=A\P
  have ze:Z⊆E:=Finset.inter_subset_right
  have cls:=F.classEquation bp
  have card:E.card=9:=F.exteriorSize
  have yz:=Finset.card_sdiff_add_card_eq_card ze
  change Y.card+Z.card=E.card at yz
  change edges P B+Z.card=B.card+(B∩L).card at cls
  have ya:Y.card≤1:=by omega
  let H:=exterior L (!c)
  let O:=X\H
  have oa : ∀q∈O,1≤degree L q:=by
    intro q qm; obtain ⟨qx,qh⟩:=Finset.mem_sdiff.mp qm
    have col:=ap (Finset.mem_sdiff.mp qx).1
    by_contra! no
    apply qh; apply Finset.mem_filter.mpr
    exact ⟨by simpa only [Bool.not_not] using col,by omega⟩
  have oh : O.card≤edges X L:=by
    have le:=Finset.sum_le_sum oa
    have more:=Finset.sum_le_sum_of_subset (f:=degree L) (show O⊆X from Finset.sdiff_subset)
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at le
    exact (le.trans more).trans_eq (symmetric L X)
  have small (y) (ym:y∈Y) : degree X y≤2+O.card:=by
    have ye:=(Finset.mem_sdiff.mp ym).1
    obtain ⟨yc,zero⟩:=Finset.mem_filter.mp ye
    have outside:y∉L:=fun yl=>by have te:=F.twoL y yl; omega
    have d:=F.flip.exteriorDegree (mem_sameColor.mp yc) outside
    change degree H y=2+degree P y at d
    let U:=X∩H
    have card : degree X y=degree U y+degree O y:=by
      have part:=splitShore (Finset.inter_subset_left : U⊆X) ({y}:Finset V)
      have eq : X \ U=O:=by ext q; simp [U,O]
      change edges (X \ U) {y}+edges U {y}=edges X {y} at part
      rw [eq] at part
      simpa only [edges,Finset.sum_singleton,Nat.add_comm] using part.symm
    have l:=Packing.degreeMono (show U⊆H from Finset.inter_subset_right) y
    have v : degree O y≤O.card:=Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have lost:=Finset.sum_le_sum small; rw [Finset.sum_const,smul_eq_mul] at lost
  change edges X Y≤Y.card*(2+O.card) at lost
  have lim : edges X Y≤2+edges X L:=by
    rw [Nat.mul_add] at lost
    have xy:=Nat.mul_le_mul ya oh
    rw [Nat.one_mul] at xy
    have mult:=Nat.mul_le_mul_right 2 ya
    omega
  have full : edges X E=2*X.card+edges X L:=by
    have one (q) (qm:q∈X):degree E q=2+degree L q:=
      F.exteriorDegree (mem_sameColor.mp (ap (Finset.mem_sdiff.mp qm).1)) (Finset.mem_sdiff.mp qm).2
    have sum:=Finset.sum_congr rfl one
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm X.card] at sum
    rw [symmetric X E,symmetric X L]; exact sum
  have sz:=Finset.card_sdiff_add_card_eq_card pa
  have ps:=F.sizeP
  have xy:=Finset.sum_sdiff (f:=degree X) ze
  change edges X Y+edges X Z=edges X E at xy
  have zb:=edgesMono (Finset.Subset.refl X) (show Z⊆B from Finset.inter_subset_left)
  have pz:=splitShore pa B
  change edges X B+edges P B=edges A B at pz
  change X.card+P.card=A.card at sz
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.TriangleFrame.openWedge
