import PEqualNP.Research.L_meta_8101.L_meta_8101_P17DisjointCharge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17NamedBare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17RecoverRight
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBank
namespace Cached8101.Cross.BlockBudget.SqBare17
open SixCore (core)
open Bare16 (BRow pureBack)
attribute [local irreducible] core near vertices pureSigns tagged
set_option maxHeartbeats 16000000
set_option maxRecDepth 60000

abbrev asym:Caps:=⟨6,3,4,2⟩
abbrev twin:Caps:=⟨6,4,3,2⟩
abbrev low:BRow:=⟨2,2,1⟩
abbrev high:BRow:=⟨4,1,0⟩
def leftPool:List BRow:=[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,2⟩,⟨0,1,3⟩,⟨0,2,0⟩,⟨0,2,1⟩,⟨0,2,2⟩,⟨0,2,3⟩,⟨0,3,0⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨0,4,2⟩,⟨0,4,3⟩,⟨0,5,0⟩,⟨0,5,1⟩,⟨0,5,2⟩,⟨0,5,3⟩,⟨0,6,0⟩,⟨0,6,1⟩,⟨0,6,2⟩,⟨0,6,3⟩,⟨1,0,0⟩,⟨1,0,1⟩,⟨1,0,2⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨1,1,2⟩,⟨1,1,3⟩,⟨1,2,0⟩,⟨1,2,1⟩,⟨1,2,2⟩,⟨1,2,3⟩,⟨1,3,0⟩,⟨1,3,1⟩,⟨1,3,2⟩,⟨1,3,3⟩,⟨1,4,0⟩,⟨1,4,1⟩,⟨1,4,2⟩,⟨1,5,0⟩,⟨1,5,1⟩,⟨1,6,0⟩,⟨2,0,0⟩,⟨2,0,1⟩,⟨2,1,0⟩,⟨2,1,1⟩,⟨2,2,0⟩,⟨2,2,1⟩,⟨2,3,0⟩,⟨3,0,0⟩,⟨3,0,1⟩,⟨3,1,0⟩,⟨3,2,0⟩,⟨3,3,0⟩,⟨4,0,0⟩,⟨4,1,0⟩,⟨5,1,0⟩]
theorem leftMem {r:BRow} (ok:localOK asym r):r∈leftPool:=by
  obtain ⟨th,gh,bv,cl⟩:=ok
  exact (by decide +kernel : ∀t g:Fin 7,∀b:Fin 4,clear asym 5 5 (max t.val g.val) b t g b → (⟨t,g,b⟩:BRow)∈leftPool)
    ⟨_,Nat.lt_succ_of_le th⟩ ⟨_,Nat.lt_succ_of_le gh⟩ ⟨_,Nat.lt_succ_of_le bv⟩ cl

theorem jointPairImpossible {r s:BRow} (rr:localOK asym r) (ss:localOK asym s) (pair:pairOK asym r s):
    ¬(jointCharge r s low high≤6 ∧ jointCharge low high r s≤6):=by
  have chk:leftPool.all (fun r=>leftPool.all fun s=>
    decide (pairOK asym r s → ¬(jointCharge r s low high≤6 ∧ jointCharge low high r s≤6)))=true:=by decide +kernel
  exact (of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp chk) _ (leftMem rr))) _ (leftMem ss))) pair

theorem forcedRight {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (nil:(mixed K f c).card=0) (alloc:actual K f c=twin)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ pureSigns K f c={i,j} ∧ pureBack F i=low ∧ pureBack F j=high:=by
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp p
  have bank:BankOK SquareBank17.bound (core K.A K.B c).card 7 5 3 12 6:=by rw [a];exact SquareBank17.checked
  obtain ⟨rr,ss,fit,tag⟩:=Five17.namedBareShore K ho pref c bank (fun v _=>maxDegree _ v) (fun v _=>maxDegree _ v)
    (emptyMode K nil) (by omega) (by omega) (by rw [alloc];decide) (by rw [alloc];decide) ij pair (Finset.card_eq_zero.mp nil) R F
  rw [k,a,alloc] at rr ss
  rw [a,k,b,alloc] at fit
  rw [k,b,alloc] at tag
  have result:=SqCert17.Right.only rr ss fit tag
  have conv {s} (w:SqCert17.Ba) (hit:SqCert17.ba (pureItem R F s)=w):pureBack F s=⟨w.t,w.g,w.b⟩:=
    congrArg (fun m:SqCert17.Ba=>(⟨m.t,m.g,m.b⟩:BRow)) hit
  rcases result with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact ⟨i,j,ij,pair,conv _ lo,conv _ hi⟩
  · exact ⟨j,i,ij.symm,pair.trans (Finset.pair_comm _ _),conv _ lo,conv _ hi⟩

theorem excludedAsym {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2) (nil:(mixed K f c).card=0) (alloc:actual K f c=asym):False:=by
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨L⟩:=getProfile K ho pref (!c);obtain ⟨G⟩:=blockedFreeRoute K ho pref L
  have op:actual K f (!c)=twin:=(actualFlip K f c).trans (congrArg Caps.flip alloc)
  obtain ⟨u,v,uv,other,lo,hi⟩:=forcedRight ho pref k b (by simpa only [Bool.not_not] using a) q
    (by rw [mixed_swap];exact nil) op L G
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp p
  obtain ⟨rr,ss,both⟩:=pairData ho pref k a ij pair nil alloc R F
  have first:=disjointCharge F G ho pref ij pair uv
  rw [lo,hi,alloc] at first
  have last:jointCharge (pureBack G u) (pureBack G v) (pureBack F i) (pureBack F j)≤(actual K f (!c)).z:=by
    cases c <;> exact disjointCharge G F ho pref uv other ij
  rw [lo,hi,op] at last
  exact jointPairImpossible rr ss both ⟨first,last⟩
end Cached8101.Cross.BlockBudget.SqBare17
#print axioms Cached8101.Cross.BlockBudget.SqBare17.excludedAsym
