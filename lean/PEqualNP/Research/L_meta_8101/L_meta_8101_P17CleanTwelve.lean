import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBare
namespace Cached8101.Cross.BlockBudget.SqBare17
open SixCore (core taggedInCore)
open Bare16 (BRow pureBack)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 14000000
abbrev isolated:Caps:=⟨12,0,0,3⟩
def fullTriple:BRow:=⟨3,3,0⟩
def triplePool:List BRow:=[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,2⟩,⟨0,1,3⟩,⟨0,2,0⟩,⟨0,2,1⟩,⟨0,2,2⟩,⟨0,2,3⟩,⟨0,3,0⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨0,4,2⟩,⟨0,4,3⟩,⟨0,5,0⟩,⟨0,5,1⟩,⟨0,5,2⟩,⟨0,5,3⟩,⟨0,6,0⟩,⟨0,6,1⟩,⟨0,6,2⟩,⟨0,6,3⟩,⟨1,1,0⟩,⟨1,2,0⟩,⟨1,3,0⟩,⟨1,4,0⟩,⟨1,5,0⟩,⟨1,6,0⟩,⟨2,2,0⟩,⟨2,3,0⟩,⟨3,3,0⟩]
theorem tripleMem {r:BRow} (ok:localOK isolated r):r∈triplePool:=by
  obtain ⟨th,gh,bv,cl⟩:=ok
  exact (by decide +kernel : ∀t g:Fin 7,∀b:Fin 4,clear isolated 5 5 (max t.val g.val) b t g b → (⟨t,g,b⟩:BRow)∈triplePool)
    ⟨_,Nat.lt_succ_of_le th⟩ ⟨_,Nat.lt_succ_of_le gh⟩ ⟨_,Nat.lt_succ_of_le bv⟩ cl
theorem actualTriples {r s:BRow} (rr:localOK isolated r) (ss:localOK isolated s) (pair:pairOK isolated r s):
    r=fullTriple ∧ s=fullTriple:=by
  have chk:triplePool.all (fun a=>triplePool.all fun b=>decide (pairOK isolated a b → a=fullTriple ∧ b=fullTriple))=true:=by decide +kernel
  exact (of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp chk) _ (tripleMem rr))) _ (tripleMem ss))) pair

theorem saturatedDegree {A B:Finset V} {d:Nat} (eq:edges B A=A.card*d) (all:∀q∈A,d≤degree B q):
    ∀q∈A,degree B q=d:=by
  classical
  intro q qm
  have lo: (A.erase q).card*d≤∑u∈A.erase q,degree B u:=by
    calc
      _ = ∑_u∈A.erase q,d:=by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ _:=Finset.sum_le_sum (fun u um=>all u (Finset.mem_erase.mp um).2)
  have split:=Finset.sum_erase_add A (degree B) qm
  change _=edges B A at split
  have sz:=Finset.card_erase_add_one qm
  have full:A.card*d=(A.erase q).card*d+d:=by rw [←sz,Nat.add_mul,Nat.one_mul]
  have base:=all q qm;omega

theorem noHitOfZero {X:Finset V} {p} (nil:degree X p=0):p∉X.biUnion near:=by
  rintro pm;obtain ⟨q,qx,ed⟩:=Finset.mem_biUnion.mp pm
  have big:0<degree X p:=Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨qx,near_mem.mpr (near_mem.mp ed).symm⟩⟩
  omega
theorem isolatedDegrees {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (p:(pureSigns K f c).card=2)
    (nil:(mixed K f c).card=0) (alloc:actual K f c=isolated):
    (∀v∈tagged f c,degree (tagged f (!c)) v=2) ∧ (∀v∈fringe K f c,degree (fringe K f (!c)) v=1):=by
  classical
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp p
  obtain ⟨rr,ss,details⟩:=pairData ho pref k a ij pair nil alloc R F
  obtain ⟨fi,fj⟩:=actualTriples rr ss details
  have rows (s) (sp:s∈pureSigns K f c):pureBack F s=fullTriple:=by
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at sp
    rcases sp with rfl|rfl
    · exact fi
    · exact fj
  let T:=tagged f c;let U:=fringe K f c;let M:=tagged f (!c);let Y:=fringe K f (!c)
  have tc:T.card=6:=(taggedCount ho c).trans k
  have uc:U.card=3:=by change (core K.A K.B c \ T).card=3;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,tc]
  have ez:edges T M=12:=congrArg Caps.z alloc
  have ey:edges T Y=0:=congrArg Caps.y alloc
  have ew:edges U Y=3:=congrArg Caps.w alloc
  have dry:∀v∈T,degree Y v=0:=saturatedDegree (d:=0) (by rw [symmetric Y T,ey,Nat.mul_zero]) (fun _ _=>Nat.zero_le _)
  constructor
  · apply saturatedDegree (by rw [symmetric M T,ez,tc])
    intro v vt
    obtain ⟨s,sp,_,hit⟩:=corePureSign K ho (taggedInCore ho pref c vt)
    have vm:v∈FreeRoute.G K f c s:=Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨vt,(Finset.mem_inter.mp hit).1⟩,
      noHitOfZero (dry v vt)⟩
    have bound:=F.clearIncoming ho pref vm
    have live:F.t s=3:=congrArg BRow.t (rows s sp)
    omega
  · apply saturatedDegree (by rw [symmetric Y U,ew,uc])
    intro v vu
    change 1≤degree Y v
    by_contra small
    have zero:degree Y v=0:=by omega
    obtain ⟨s,sp,_,hit⟩:=corePureSign K ho ((Finset.mem_sdiff.mp vu).1)
    have vm:v∈FreeRoute.B K f c s:=Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨vu,(Finset.mem_inter.mp hit).1⟩,noHitOfZero zero⟩
    have no:FreeRoute.b K f c s=0:=congrArg BRow.b (rows s sp)
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨v,vm⟩)) no
end Cached8101.Cross.BlockBudget.SqBare17
#print axioms Cached8101.Cross.BlockBudget.SqBare17.isolatedDegrees
