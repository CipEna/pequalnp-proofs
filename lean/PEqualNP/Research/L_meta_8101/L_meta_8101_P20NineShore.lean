import PEqualNP.Research.L_meta_8101.L_meta_8101_P20NineRows
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20CoreClasses
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Refinement
namespace Cached8101.Cross.BlockBudget.Owners20.Nine
open SixCore (core taggedInCore)
open ProfileRoute (h)
open Restricted (omissions)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 2000000

theorem nineShore {K f c s} (R:ProfileRoute K f c) (ho:∀a,Owns K.A K.B a (f a))
    (pref:PrefersSingles K.A K.B f) (k:(paired f).card=9)
    (full:tagged f (!c)=core K.A K.B (!c)) (p:(pureSigns K f c).card=3)
    (mix:mixed K f c={s}) (thin:Allowed K f c 1) (D:actual K f c=⟨16,0,0,0⟩):
    (∀i∈pureSigns K f c,h K f c i=3) ∧ h K f c s=2 ∧
    (omissions K c s).card≤1 ∧ (∀y∈tagged f (!c),1≤degree (tagged f c) y):=by
  classical
  obtain ⟨i,j,l,ij,il,jl,tri⟩:=Finset.card_eq_three.mp p
  have nil:unpairedCoreSigns K f c=∅:=by unfold unpairedCoreSigns;rw [←full,Finset.sdiff_self,Finset.image_empty]
  let H:=h K f c
  let O:=tagMarkers K f c
  let row (u:OperandId 20):Row:=(R.n u,H u)
  have three (v:OperandId 20→Nat):(∑u∈pureSigns K f c,v u)=v i+v j+v l:=by
    simp [tri,ij,il,jl,Nat.add_assoc]
  have parts (v:OperandId 20→Nat):(∑u∈labelsAll K f c,v u)=v i+v j+v l+v s:=by
    rw [sumParts,three,mix,nil,Finset.sum_singleton,Finset.sum_empty,Nat.add_zero]
  have mem (u):row u∈rows:=by
    have cap:=R.holdBounds ho pref (d:=5) (fun y _=>maxDegree _ y) u
    have ch: H u≤9:=(Finset.card_le_card Finset.inter_subset_left).trans_eq ((taggedCount ho c).trans k)
    exact inRows cap.2.1 ch cap.1 (fun pos=>(Nat.le_add_right _ _).trans (cap.2.2.1 pos))
      (fun many=>(Nat.le_add_right _ _).trans (cap.2.2.2 many))
  have total:=R.toPacking.groupSum
  change (∑u∈labelsAll K f c,R.n u)=(tagged f c).card at total
  rw [parts,taggedCount ho,k] at total
  have en:=R.totalCharges.1
  change (∑u∈labelsAll K f c,energy (row u))≤(actual K f c).z at en
  rw [parts,D] at en
  have need:=(pureNeeds K ho pref c).1
  rw [three,taggedCount ho,k] at need
  have demand:=tagSums K (c:=c) ho pref;dsimp only at demand
  change (paired f).card*((paired f).card-1)≤(actual K f c).z+
    (∑u∈pureSigns K f c,H u*O u)+(∑u∈mixed K f c,H u*O u)+((paired f).card-1)*(actual K f c).y at demand
  rw [k,D,three,mix,Finset.sum_singleton] at demand
  have ds (u):H u*O u≤capacity (row u):=by
    have dj:=disjointMarkers (c:=c) (s:=u) ho
    change H u+O u≤(paired f).card at dj;rw [k] at dj
    change H u*O u≤H u*(9-H u)
    exact Nat.mul_le_mul_left _ (by omega)
  have bound:=thin s (mix ▸ Finset.mem_singleton_self _)
  have ms:H s*O s≤H s:=by
    by_cases pos:0<H s
    · have oc:O s≤1:=(Finset.card_le_card Finset.inter_subset_right).trans (bound.2 pos)
      simpa using Nat.mul_le_mul_left (H s) oc
    · have hz:H s=0:=by omega
      rw [hz,Nat.zero_mul]
  have a:=ds i;have b:=ds j;have d:=ds l
  have demand':72≤16+capacity (row i)+capacity (row j)+capacity (row l)+(row s).2:=by
    change 72≤16+(H i*O i+H j*O j+H l*O l)+H s*O s+0 at demand
    change 72≤16+capacity (row i)+capacity (row j)+capacity (row l)+H s;omega
  have nl:=R.toPacking.groupCapThree l;have ns:=R.toPacking.groupCapThree s
  change R.n l≤3 at nl;change R.n s≤3 at ns
  have ijmin:3≤(row i).1+(row j).1:=by change 3≤R.n i+R.n j;omega
  have ijlmin:6≤(row i).1+(row j).1+(row l).1:=by change 6≤R.n i+R.n j+R.n l;omega
  obtain ⟨ci,cj,cl,cs⟩:=valid _ (mem i) _ (mem j) ijmin _ (mem l) ijlmin _ (mem s) total en need demand'
  have pureH (u) (um:u∈pureSigns K f c):H u=3:=by
    rcases (by simpa only [tri,Finset.mem_insert,Finset.mem_singleton] using um : u=i ∨ u=j ∨ u=l) with rfl|rfl|rfl
    exact ci; exact cj;exact cl
  have mixH:H s=2:=cs
  refine ⟨pureH,mixH,bound.2 (by change 0<H s;omega),?_⟩
  intro y ym
  have image:(tagged f c).image R.toPacking.mate=tagged f (!c):=Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr R.toPacking.mates) (by
      rw [Finset.card_image_of_injOn R.toPacking.unique,taggedCount ho,taggedCount ho])
  obtain ⟨u,ut,rfl⟩:=Finset.mem_image.mp (image.symm ▸ ym)
  let v:=R.toPacking.label u
  have lab:v∈labelsAll K f c:=R.toPacking.labels u ut
  have free:v∈freeFor K f c:=by simpa [labelsAll,nil] using lab
  have hv:2≤H v:=by
    by_cases pr:v∈pureSigns K f c;exact (pureH v pr).ge.trans' (by decide)
    have mixed:v∈mixed K f c:=Finset.mem_sdiff.mpr ⟨free,pr⟩
    have eq:v=s:=Finset.mem_singleton.mp (mix ▸ mixed)
    rw [eq,mixH]
  have pg:u∈R.toPacking.group v:=Finset.mem_filter.mpr ⟨ut,rfl⟩
  have low:= (R.perTag pg).1
  change H v-1≤_ at low;omega
end Cached8101.Cross.BlockBudget.Owners20.Nine
#print axioms Cached8101.Cross.BlockBudget.Owners20.Nine.nineShore
