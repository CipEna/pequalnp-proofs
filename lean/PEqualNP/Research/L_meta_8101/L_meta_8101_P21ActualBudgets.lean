import PEqualNP.Research.L_meta_8101.L_meta_8101_P21RoleCounts
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] core vertices near pureSigns paired sideKind
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
def Ledger.mass (L:Ledger) (v:Atom→Nat):Nat:=(∑s∈L.P,v (L.pu s))+(∑s∈L.X,v (L.ex s))+∑s∈L.M,v (L.mi s)
theorem castMass (L:Ledger) (v:Atom→Nat):L.total (fun s=>(v s:Int))=(L.mass v:Int):=by simp [Ledger.mass,Ledger.total]
theorem minusMass (L:Ledger) (v:Atom→Nat):L.total (fun s=>-(v s:Int))=-(L.mass v:Int):=by simp [Ledger.mass,Ledger.total] <;> abel
theorem freeParts {α:Type} [AddCommMonoid α] (K:Candidate) (f:V→OperandId 20) (c) (z:OperandId 20→α):
    (∑s∈freeFor K f c,z s)=(∑s∈pureSigns K f c,z s)+∑s∈mixed K f c,z s:=by
  have eq:=Finset.sum_sdiff (f:=z) (pureSubsetFree (K:=K) (f:=f) (c:=c))
  exact eq.symm.trans (add_comm ..)
theorem orderedParts {α:Type} [AddCommMonoid α] (K:Candidate) (f:V→OperandId 20) (c) (z:OperandId 20→α):
    (∑s∈labelsAll K f c,z s)=(∑s∈pureSigns K f c,z s)+(∑s∈unpairedCoreSigns K f c,z s)+∑s∈mixed K f c,z s:=by
  rw [sumParts];ac_rfl
theorem actualBudgets {K f c d r e} (rev:Bool) (ho:∀p,Owns K.A K.B p (f p))
    (pref:PrefersSingles K.A K.B f) {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (geo:excess (core K.A K.B c) (core K.A K.B (!c)) 2≤e):
    ∀i,(deck F rev).total (fun s=>feat s i)≤(paramsOf K f c rev d r e).bound i:=by
  classical
  let P:=pureSigns K f c;let X:=unpairedCoreSigns K f c;let M:=mixed K f c
  let k:=(paired f).card;let D:=actual K f c
  let T:=tagged f c;let U:=fringe K f c
  let H:=h K f c;let Vv:=v K f c;let G:=FreeRoute.g K f c;let B:=FreeRoute.b K f c
  let N:=R.n;let Z:=F.t;let OT:=tagMarkers K f c;let OF:=omF K f c;let O:=(fun s=>(omissions K c s).card)
  have tc:T.card=k:=taggedCount ho c
  have uc:U.card=(core K.A K.B c).card-k:=Fringe18.fringeCount ho pref c
  have actualU:(paramsOf K f c rev d r e).u=U.card:=uc.symm
  have ns: (∑s∈labelsAll K f c,N s)=k:=R.toPacking.groupSum.trans tc
  have ts: (∑s∈freeFor K f c,Z s)=k:=F.count ho
  obtain ⟨ph,pv⟩:=pureNeeds K ho pref c;rw [taggedCount ho] at ph
  obtain ⟨pg,pb⟩:=FreeRoute.pureCover K ho pref c
  obtain ⟨dt,df⟩:=R.splitDemand ho pref
  obtain ⟨en0,x0⟩:=R.totalCharges;obtain ⟨ce0,cb0⟩:=F.totals ho pref
  have ot:=markerSum K ho c
  have ofr:=Prices19.fringeOmissions (c:=c) ho
  have wd:=labelWidth (f:=f) (c:=c) ho
  have sg:=Fringe18.fringeDemand F ho pref
  have tl:=(primaryOwnerTail R ho pref 2).trans geo
  have liftT: (∑s∈P,H s*OT s)≤∑s∈P,H s*(k-H s):=Finset.sum_le_sum fun s _=>
    Nat.mul_le_mul_left _ (omissionParts (c:=c) ho pref s).2.1
  have liftF: (∑s∈P,H s*OF s)≤∑s∈P,H s*(U.card-Vv s):=Finset.sum_le_sum fun s _=>
    Nat.mul_le_mul_left _ (omissionParts (c:=c) ho pref s).2.2
  change k*(k-1)≤D.z+∑s∈labelsAll K f c,H s*OT s at dt
  change k*U.card≤D.x+∑s∈labelsAll K f c,H s*OF s at df
  rw [orderedParts] at dt df
  have tag: k*(k-1)≤D.z+((∑s∈P,H s*(k-H s))+(∑s∈X,H s*OT s)+∑s∈M,H s*OT s):=by
    dsimp only [P,X,M] at *;omega
  have fr: k*U.card≤D.x+((∑s∈P,H s*(U.card-Vv s))+(∑s∈X,H s*OF s)+∑s∈M,H s*OF s):=by
    dsimp only [P,X,M] at *;omega
  have partsO(s):OT s+OF s=O s:=(omissionParts (c:=c) ho pref s).1
  have q0:(deck F rev).mass (fun s=>s.qty 0)=(∑s∈labelsAll K f c,N s):=by
    rw [orderedParts]
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q1:(deck F rev).mass (fun s=>s.qty 1)=(∑s∈freeFor K f c,Z s):=by
    rw [freeParts]
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q2:(deck F rev).mass (fun s=>s.qty 2)=(∑s∈P,H s):=by
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q3:(deck F rev).mass (fun s=>s.qty 3)=(∑s∈P,Vv s):=by
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q4:(deck F rev).mass (fun s=>s.qty 4)=(∑s∈P,G s):=by
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q5:(deck F rev).mass (fun s=>s.qty 5)=(∑s∈P,B s):=by
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q6:(deck F rev).mass (fun s=>s.qty 6)=((∑s∈P,H s*(k-H s))+(∑s∈X,H s*OT s)+∑s∈M,H s*OT s):=by
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q7:(deck F rev).mass (fun s=>s.qty 7)=((∑s∈P,H s*(U.card-Vv s))+(∑s∈X,H s*OF s)+∑s∈M,H s*OF s):=by
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q8:(deck F rev).mass (fun s=>s.qty 8)=(∑s∈labelsAll K f c,en (N s) (H s)):=by
    rw [orderedParts]
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q9:(deck F rev).mass (fun s=>s.qty 9)=(∑s∈labelsAll K f c,N s*Vv s):=by
    rw [orderedParts]
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q10:(deck F rev).mass (fun s=>s.qty 10)=(∑s∈freeFor K f c,ce (Z s) (G s)):=by
    rw [freeParts]
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q11:(deck F rev).mass (fun s=>s.qty 11)=(∑s∈freeFor K f c,Z s*B s):=by
    rw [freeParts]
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q12:(deck F rev).mass (fun s=>s.qty 12)=(∑s∈X,OT s):=by
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q13:(deck F rev).mass (fun s=>s.qty 13)=(∑s∈X,OF s):=by
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q14:(deck F rev).mass (fun s=>s.qty 14)=(∑s∈labelsAll K f c,H s):=by
    rw [orderedParts]
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q15:(deck F rev).mass (fun s=>s.qty 15)=(∑s∈freeFor K f c,Fringe18.fringePay (Z s) (G s) (Vv s)):=by
    rw [freeParts]
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  have q16:(deck F rev).mass (fun s=>s.qty 16)=(∑s∈labelsAll K f c,N s*(H s-1+Vv s-2))+(∑s∈X,(O s-2)):=by
    rw [orderedParts]
    simp [Ledger.mass,deck,point,Atom.qty,Atom.extra,Atom.pure,tailCost,P,X,M,N,Z,H,Vv,G,B,OT,OF,k,U,en,ce,show ∀s,tagMarkers K f c s+omF K f c s=O s from partsO,Finset.sum_add_distrib] <;> omega
  intro i;fin_cases i
  · change (deck F rev).total (fun s=>-(s.qty 0:Int))≤_
    rw [minusMass,q0]
    change _≤-(k:Int)
    have hh: (∑s∈labelsAll K f c,N s)=k:=ns
    rw [hh]
  · change (deck F rev).total (fun s=>-(s.qty 1:Int))≤_
    rw [minusMass,q1]
    change _≤-(k:Int)
    have hh: (∑s∈freeFor K f c,Z s)=k:=ts
    rw [hh]
  · change (deck F rev).total (fun s=>-(s.qty 2:Int))≤_
    rw [minusMass,q2]
    change _≤-(k:Int)
    have hh: k≤∑s∈P,H s:=ph
    exact neg_le_neg (by exact_mod_cast hh)
  · change (deck F rev).total (fun s=>-(s.qty 3:Int))≤_
    rw [minusMass,q3]
    have uu: (core K.A K.B c).card-(paired f).card=U.card:=uc.symm
    change _≤-(((core K.A K.B c).card-(paired f).card:Nat):Int)
    rw [uu]
    have hh: U.card≤∑s∈P,Vv s:=pv
    exact neg_le_neg (by exact_mod_cast hh)
  · change (deck F rev).total (fun s=>-(s.qty 4:Int))≤_
    rw [minusMass,q4]
    change _≤(D.y:Int)-k
    have hh: k≤(∑s∈P,G s)+D.y:=pg
    omega
  · change (deck F rev).total (fun s=>-(s.qty 5:Int))≤_
    rw [minusMass,q5]
    have uu: (core K.A K.B c).card-(paired f).card=U.card:=uc.symm
    change _≤(D.w:Int)-(((core K.A K.B c).card-(paired f).card:Nat):Int)
    rw [uu]
    have hh: U.card≤(∑s∈P,B s)+D.w:=pb
    omega
  · change (deck F rev).total (fun s=>-(s.qty 6:Int))≤_
    rw [minusMass,q6]
    change _≤(D.z:Int)-(k*(k-1):Nat)
    omega
  · change (deck F rev).total (fun s=>-(s.qty 7:Int))≤_
    rw [minusMass,q7]
    have uu: (core K.A K.B c).card-(paired f).card=U.card:=uc.symm
    change _≤(D.x:Int)-(k*((core K.A K.B c).card-(paired f).card):Nat)
    rw [uu]
    omega
  · change (deck F rev).total (fun s=>(s.qty 8:Int))≤_
    rw [castMass,q8]
    change _≤(D.z:Int)
    have hh: (∑s∈labelsAll K f c,en (N s) (H s))≤D.z:=en0
    exact_mod_cast hh
  · change (deck F rev).total (fun s=>(s.qty 9:Int))≤_
    rw [castMass,q9]
    change _≤(D.x:Int)
    have hh: (∑s∈labelsAll K f c,N s*Vv s)≤D.x:=x0
    exact_mod_cast hh
  · change (deck F rev).total (fun s=>(s.qty 10:Int))≤_
    rw [castMass,q10]
    change _≤(D.z:Int)
    have hh: (∑s∈freeFor K f c,ce (Z s) (G s))≤D.z:=ce0
    exact_mod_cast hh
  · change (deck F rev).total (fun s=>(s.qty 11:Int))≤_
    rw [castMass,q11]
    change _≤(D.x:Int)
    have hh: (∑s∈freeFor K f c,Z s*B s)≤D.x:=cb0
    exact_mod_cast hh
  · change (deck F rev).total (fun s=>(s.qty 12:Int))≤_
    rw [castMass,q12]
    change _≤(D.y:Int)
    have hh: (∑s∈X,OT s)≤D.y:=ot
    exact_mod_cast hh
  · change (deck F rev).total (fun s=>(s.qty 13:Int))≤_
    rw [castMass,q13]
    change _≤(D.w:Int)
    have hh: (∑s∈X,OF s)≤D.w:=ofr
    exact_mod_cast hh
  · change (deck F rev).total (fun s=>(s.qty 14:Int))≤_
    rw [castMass,q14]
    change _≤3*(k:Int)
    have hh: (∑s∈labelsAll K f c,H s)≤3*k:=wd
    exact_mod_cast hh
  · change (deck F rev).total (fun s=>-(s.qty 15:Int))≤_
    rw [minusMass,q15]
    have uu: (core K.A K.B c).card-(paired f).card=U.card:=uc.symm
    change _≤-(((core K.A K.B c).card-(paired f).card:Nat):Int)
    rw [uu]
    have hh: U.card≤∑s∈freeFor K f c,Fringe18.fringePay (Z s) (G s) (Vv s):=sg
    exact neg_le_neg (by exact_mod_cast hh)
  · change (deck F rev).total (fun s=>(s.qty 16:Int))≤_
    rw [castMass,q16]
    change _≤(e:Int)
    have hh: (∑s∈labelsAll K f c,N s*(H s-1+Vv s-2))+(∑s∈X,(O s-2))≤e:=tl
    exact_mod_cast hh
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.actualBudgets
