import PEqualNP.Research.L_meta_8101.L_meta_8101_P12TriangleFrame
namespace Cached8101.Cross.TriangleFrame
attribute [local irreducible] near
set_option maxHeartbeats 1000000
variable {c P L} (F : TriangleFrame c P L)
include F

/-- If a triangle has no further incident selected line through its three
points, all the other selected lines must come from its nine exterior lines. -/
theorem isolationCost {A B : Finset V} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (pa:P⊆A) (lb:L⊆B) (iso:∀p∈P,degree B p≤2) (large:10≤B.card) :
    2*A.card+2*B.card≤edges A B+24:=by
  classical
  let E:=exterior P c; let Z:=B\L; let Y:=E\Z; let X:=A\P
  have six : edges P L=6:=by unfold edges; rw [Finset.sum_congr rfl F.twoL,Finset.sum_const,smul_eq_mul,F.sizeL]
  have atMost : edges P B≤6:=by
    rw [symmetric]; change (∑p∈P,degree B p)≤6
    have le:=Finset.sum_le_sum iso
    simpa only [Finset.sum_const,smul_eq_mul,F.sizeP] using le
  have zsum : edges P Z=0:=by
    have eq:=Finset.sum_sdiff (f:=degree P) lb; change edges P Z+edges P L=edges P B at eq
    omega
  have ze : Z⊆E:=by
    intro y yz
    have lim:=Finset.single_le_sum (fun i (_:i∈Z)=>Nat.zero_le (degree P i)) yz
    change degree P y≤edges P Z at lim
    exact Finset.mem_filter.mpr ⟨bp (Finset.mem_sdiff.mp yz).1,by omega⟩
  have yz:=Finset.card_sdiff_add_card_eq_card ze; change Y.card+Z.card=E.card at yz
  have bz:=Finset.card_sdiff_add_card_eq_card lb; change Z.card+L.card=B.card at bz
  have yb : Y.card+B.card=12:=by have sz:E.card=9:=F.exteriorSize; have sl:=F.sizeL; omega
  have ya : Y.card≤2:=by omega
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
  have lim : edges X Y≤2*Y.card+2*edges X L:=by
    rw [Nat.mul_add] at lost
    have xy:=Nat.mul_le_mul ya oh
    omega
  have full : edges X E=2*X.card+edges X L:=by
    have one (q) (qm:q∈X):degree E q=2+degree L q:=
      F.exteriorDegree (mem_sameColor.mp (ap (Finset.mem_sdiff.mp qm).1)) (Finset.mem_sdiff.mp qm).2
    have sum:=Finset.sum_congr rfl one
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm X.card] at sum
    rw [symmetric X E,symmetric X L]; exact sum
  have sz:=Finset.card_sdiff_add_card_eq_card pa; change X.card+P.card=A.card at sz
  have xy:=Finset.sum_sdiff (f:=degree X) ze; change edges X Y+edges X Z=edges X E at xy
  have bz':=Finset.sum_sdiff (f:=degree X) lb; change edges X Z+edges X L=edges X B at bz'
  have pz:=splitShore pa B; change edges X B+edges P B=edges A B at pz
  have lbP : 6≤edges P B:=six ▸ Finset.sum_le_sum_of_subset (f:=degree P) lb
  have ps:=F.sizeP
  omega
end Cached8101.Cross.TriangleFrame
#print axioms Cached8101.Cross.TriangleFrame.isolationCost
