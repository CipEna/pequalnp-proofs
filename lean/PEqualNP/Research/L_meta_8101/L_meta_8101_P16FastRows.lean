import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareRows
namespace Cached8101.Cross.BlockBudget.Bare16
def fast (pool:Nat→List BRow) (mix:Nat→Nat→Bool) (kind th:Nat):Nat→Nat→Nat→Nat→Nat→Nat→Nat→Bool
 | 0,t,z,_,g,b,v=>decide (g=0 ∧ b=0 ∧ mix t z=true → goal kind th v)
 | p+1,t,z,x,g,b,v=>(List.range (t+1)).all fun n=>(pool n).all fun r=>
   if ez r≤z ∧ xx r≤x then fast pool mix kind th p (t-r.t) (z-ez r) (x-xx r) (g-r.g) (b-r.b) (v+metric kind r) else true
theorem fastEq {u k D m pool mix kind th} (s:∀n:Fin (k+1),pool n=rows k u D n)
    (f:∀t:Fin (k+1),∀z:Fin (D.z+1),mix t z=mz k D m t z)
    (p t z x g b v) (tk:t≤k) (zk:z≤D.z):
    fast pool mix kind th p t z x g b v=run k u D m kind th p t z x g b v:=by
  induction p generalizing t z x g b v with
  | zero=>simp only [fast,run,f ⟨t,by omega⟩ ⟨z,by omega⟩]
  | succ p ih=>
    simp only [fast,run]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h n nm <;> have nn:=s ⟨n,by have :=List.mem_range.mp nm;omega⟩
    · intro r rm;specialize h n nm r (by rwa [nn])
      by_cases ok:ez r≤z ∧ xx r≤x
      · simp only [if_pos ok] at h ⊢
        rwa [ih _ _ _ _ _ _ ((Nat.sub_le ..).trans tk) ((Nat.sub_le ..).trans zk)] at h
      · simp only [if_neg ok]
    · intro r rm;specialize h n nm r (nn ▸ rm)
      by_cases ok:ez r≤z ∧ xx r≤x
      · simp only [if_pos ok] at h ⊢
        rwa [ih _ _ _ _ _ _ ((Nat.sub_le ..).trans tk) ((Nat.sub_le ..).trans zk)]
      · simp only [if_neg ok]
end Cached8101.Cross.BlockBudget.Bare16
