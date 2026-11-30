import PEqualNP.Research.L_meta_8101.L_meta_8101_P20BackBool
namespace Cached8101.Cross.BlockBudget.Owners20.Seven.P20Proof7Z15X0X0X1
open SqCert17 (Pr Ba)
set_option maxHeartbeats 120000000
set_option maxRecDepth 100000
abbrev D:Caps:=⟨15,0,0,1⟩
def P:List Pr:=[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,2⟩,⟨0,2,0⟩,⟨0,2,1⟩,⟨0,2,2⟩,⟨0,3,0⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨0,4,2⟩,⟨0,5,0⟩,⟨0,5,1⟩,⟨0,5,2⟩,⟨0,6,0⟩,⟨0,6,1⟩,⟨0,6,2⟩,⟨0,7,0⟩,⟨0,7,1⟩,⟨0,7,2⟩,⟨1,1,0⟩,⟨1,2,0⟩,⟨1,3,0⟩,⟨1,4,0⟩,⟨1,5,0⟩,⟨1,6,0⟩,⟨2,2,0⟩,⟨2,3,0⟩,⟨3,3,0⟩]
def M:List Pr:=[⟨0,0,0⟩,⟨0,1,0⟩,⟨0,2,0⟩,⟨0,3,0⟩,⟨0,4,0⟩,⟨0,5,0⟩,⟨0,6,0⟩,⟨0,7,0⟩,⟨1,1,0⟩,⟨1,2,0⟩,⟨1,3,0⟩,⟨1,4,0⟩,⟨1,5,0⟩,⟨1,6,0⟩,⟨2,2,0⟩,⟨2,3,0⟩,⟨3,3,0⟩]
def keys:List Key:=[⟨3,0,4,2,4,0,7⟩,⟨3,2,4,0,3,0,6⟩,⟨3,2,4,0,6,0,3⟩,⟨3,2,4,0,6,1,3⟩,⟨4,0,3,2,3,0,6⟩,⟨4,0,3,2,6,0,3⟩,⟨4,0,3,2,6,1,3⟩,⟨4,0,4,2,3,0,6⟩,⟨4,0,4,2,6,0,3⟩,⟨4,0,4,2,6,1,3⟩,⟨4,2,3,0,4,0,7⟩,⟨4,2,4,0,3,0,6⟩,⟨4,2,4,0,6,0,3⟩,⟨4,2,4,0,6,1,3⟩]
def out:List State:=[]
def B:Nat→Nat→List Ba
| 0,0=>[⟨0,0,0⟩]
| 0,1=>[⟨0,0,0⟩,⟨0,0,1⟩]
| 0,2=>[⟨0,0,1⟩,⟨0,0,2⟩]
| 1,0=>[⟨0,1,0⟩,⟨1,1,0⟩]
| 1,1=>[⟨0,1,0⟩,⟨0,1,1⟩,⟨1,1,0⟩]
| 1,2=>[⟨0,1,1⟩,⟨0,1,2⟩]
| 2,0=>[⟨0,2,0⟩,⟨1,2,0⟩,⟨2,2,0⟩]
| 2,1=>[⟨0,2,0⟩,⟨0,2,1⟩,⟨1,2,0⟩,⟨2,2,0⟩]
| 2,2=>[⟨0,2,1⟩,⟨0,2,2⟩]
| 3,0=>[⟨0,3,0⟩,⟨1,3,0⟩,⟨2,3,0⟩,⟨3,3,0⟩]
| 3,1=>[⟨0,3,0⟩,⟨0,3,1⟩,⟨1,3,0⟩,⟨2,3,0⟩,⟨3,3,0⟩]
| 3,2=>[⟨0,3,1⟩,⟨0,3,2⟩]
| 4,0=>[⟨0,4,0⟩,⟨1,4,0⟩]
| 4,1=>[⟨0,4,0⟩,⟨0,4,1⟩,⟨1,4,0⟩]
| 4,2=>[⟨0,4,1⟩,⟨0,4,2⟩]
| 5,0=>[⟨0,5,0⟩,⟨1,5,0⟩]
| 5,1=>[⟨0,5,0⟩,⟨0,5,1⟩,⟨1,5,0⟩]
| 5,2=>[⟨0,5,1⟩,⟨0,5,2⟩]
| 6,0=>[⟨0,6,0⟩,⟨1,6,0⟩]
| 6,1=>[⟨0,6,0⟩,⟨0,6,1⟩,⟨1,6,0⟩]
| 6,2=>[⟨0,6,1⟩,⟨0,6,2⟩]
| 7,0=>[⟨0,7,0⟩]
| 7,1=>[⟨0,7,0⟩,⟨0,7,1⟩]
| 7,2=>[⟨0,7,1⟩,⟨0,7,2⟩]
| _,_=>[]
theorem primaryOK:primaryTest D P M keys:=rowsSound (by decide) (by decide +kernel)
theorem backOK:backTest D B keys out:=backupsSound (by decide +kernel)
def certificate:Tables D out:=by
  refine ⟨P,M,B,keys,?_,?_,?_,primaryOK,backOK⟩
  · intro r good;obtain ⟨hk,vu,n3,_,_,_,prm,_⟩:=good
    exact (by decide +kernel : ∀n:Fin 4,∀h:Fin 8,∀v:Fin 3,primary D 5 n h v → (⟨n,h,v⟩:Pr)∈P)
      ⟨_,Nat.lt_succ_of_le n3⟩ ⟨_,Nat.lt_succ_of_le hk⟩ ⟨_,Nat.lt_succ_of_le vu⟩ prm
  · intro r good;obtain ⟨hk,vu,n3,_,_,_,prm,_⟩:=good
    exact (by decide +kernel : ∀n:Fin 4,∀h:Fin 8,∀v:Fin 1,primary D 5 n h v → (⟨n,h,v⟩:Pr)∈M)
      ⟨_,Nat.lt_succ_of_le n3⟩ ⟨_,Nat.lt_succ_of_le hk⟩ ⟨_,Nat.lt_succ_of_le vu⟩ prm
  · decide +kernel
end Cached8101.Cross.BlockBudget.Owners20.Seven.P20Proof7Z15X0X0X1
#print axioms Cached8101.Cross.BlockBudget.Owners20.Seven.P20Proof7Z15X0X0X1.certificate
