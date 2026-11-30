import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Asymmetric
namespace Cached8101.Cross
set_option maxHeartbeats 1200000
theorem sixCheapTags {z x y w : Nat} (p : TwoScores 4 4 6 3 z x y w) (budget : z+x+y+w≤12) (side : x≤y) : z≤4 := by
  obtain ⟨t,s,a,b,v,h,sum,un,⟨at',ax,av,ap,ac⟩,⟨bs,bx,bv,bp,bc⟩,zs,ys,xs,ws⟩:=p.data
  have opts : (t=0 ∧ s=6) ∨ (t=1 ∧ s=5) ∨ (t=2 ∧ s=4) ∨ (t=3 ∧ s=3) ∨ (t=4 ∧ s=2) ∨ (t=5 ∧ s=1) ∨ (t=6 ∧ s=0) := by omega
  rcases opts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at * <;> omega
end Cached8101.Cross
#print axioms Cached8101.Cross.sixCheapTags

