import PEqualNP.Research.L_meta_8101.L_meta_8101_P19FringeColumns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19NamedExtra
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19SingleBudget
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core coreMem)
open ProfileRoute (h v)
open FreeRoute (G B)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1600000

structure Frame (U:Finset V) where
  p:Fin 3→V
  inj:Function.Injective p
  image:Finset.univ.image p=U
theorem frameExists {U:Finset V} (c:U.card=3):Nonempty (Frame U):=by
  classical
  let e:=Fintype.equivFinOfCardEq (by simpa using c : Fintype.card {p // p∈U}=3)
  let f:=fun i=>(e.symm i).val
  refine ⟨⟨f,Subtype.val_injective.comp e.symm.injective,?_⟩⟩
  ext v;constructor
  · intro m;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m;exact (e.symm i).property
  · intro h;refine Finset.mem_image.mpr ⟨e ⟨v,h⟩,Finset.mem_univ _,?_⟩
    simp [f]
theorem Frame.mem {U} (J:Frame U) (i):J.p i∈U:=J.image.subset (Finset.mem_image_of_mem _ (Finset.mem_univ i))
theorem Frame.sum {U} (J:Frame U) (k:V→Nat):(∑p∈U,k p)=∑i:Fin 3,k (J.p i):=by
  exact (congrArg (fun a:Finset V=>∑p∈a,k p) J.image.symm).trans (Finset.sum_image J.inj.injOn)
theorem Frame.elements {U} (J:Frame U):U={J.p 0,J.p 1,J.p 2}:=by
  have univ:(Finset.univ:Finset (Fin 3))={0,1,2}:=by decide
  apply J.image.symm.trans;rw [univ];simp

section
attribute [local irreducible] ProfileRoute FreeRoute Aligned19.Agrees mixed
set_option genSizeOf false in
structure Routes (K:Candidate) (f:V→OperandId 20) (c:Bool) where
  i:OperandId 20
  j:OperandId 20
  ij:i≠j
  pair:pureSigns K f c={i,j}
  nil:mixed K f c=∅
  R:ProfileRoute K f c
  F:FreeRoute K f c R
  agree:Aligned19.Agrees R F
end
noncomputable abbrev Routes.left {K f c} (P:Routes K f c):Item:=pureItem P.R P.F P.i
noncomputable abbrev Routes.right {K f c} (P:Routes K f c):Item:=pureItem P.R P.F P.j
theorem routesExist {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):
    Nonempty (Routes K f c):=by
  have cnt:=partsCount K ho c;have nil:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp p
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F,agr⟩:=Aligned19.chooseAligned ho pref R
  exact ⟨⟨i,j,ij,pair,nil,R,F,agr⟩⟩

noncomputable def extrasFor {K f c} (P:Routes K f c) {U} (J:Frame U):Extras:=
  named P.R (f (J.p 0)) (f (J.p 1)) (f (J.p 2))

theorem frameOwned {K f c U} (J:Frame U) (eq:U=fringe K f (!c)) (ho:∀p,Owns K.A K.B p (f p)):
    let x:=f (J.p 0);let y:=f (J.p 1);let z:=f (J.p 2)
    x≠y ∧ x≠z ∧ y≠z ∧ unpairedCoreSigns K f c={x,y,z}:=by
  have col (n):color (J.p n)=(!c):=(coreMem.mp (Finset.mem_sdiff.mp (eq.subset (J.mem n))).1).1
  have ne (i j:Fin 3) (ij:i≠j):f (J.p i)≠f (J.p j):=fun h=>ij (J.inj (sameOwnerInjective ho ((col i).trans (col j).symm) h))
  refine ⟨ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),?_⟩
  change (fringe K f (!c)).image f=_;exact (congrArg (Finset.image f) (eq.symm.trans J.elements)).trans (by simp)

theorem tracked {K f c D bank km Z Omax U} (P:Routes K f c) (J:Frame U) (side:U=fringe K f (!c))
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (eq:actual K f c=D) (bk:BankOK bank 9 km 5 3 Z Omax) (km6:6≤km) (z:D.z≤Z) (om:D.y+D.w≤Omax):
    Linked K bank D P.left P.right (extrasFor P J) f c:=by
  classical
  let R:=P.R;let F:=P.F;let i:=P.i;let j:=P.j
  have pair:=P.pair;have nil:=P.nil;have ij:=P.ij
  have bank':BankOK bank (core K.A K.B c).card km 5 3 Z Omax:=a ▸ bk
  have bare:=Five17.namedBareShore K ho pref c bank' (fun q _=>maxDegree _ q) (fun q _=>maxDegree _ q)
    (emptyMode K (Finset.card_eq_zero.mpr nil)) (k ▸ km6) (by rw [b,k]) (eq ▸ z) (eq ▸ om) ij pair nil R F
  dsimp only at bare;rw [a,b,k,eq] at bare
  have aligned:=actualAlign ho pref P.agree k a ij pair nil
  obtain ⟨xy,xz,yz,three⟩:=frameOwned J side ho
  obtain ⟨ul,vl,wl,fit,lo⟩:=namedExtra ho pref R F k a b ij pair nil xy xz yz three
  have lower:=actualOwn ho pref F ij pair lo
  have upper:=actualIncoming ho pref F ij ((Fringe18.bareEq nil).trans pair) k
  rw [eq] at aligned fit upper
  have mass:=R.toPacking.groupSum
  rw [sumParts K f c,pair,nil,Finset.sum_pair ij,Finset.sum_empty,Nat.add_zero,taggedCount ho,k] at mass
  have dem:=Center19.primaryDemand R
  have supply:=Center19.holderCapacity F ho pref
  rw [Fringe18.bareEq nil,pair,Finset.sum_pair ij,k] at supply
  refine ⟨⟨bare.1,bare.2.1,bare.2.2.1,bare.2.2.2,aligned,ul,vl,wl,fit,lower,upper⟩,?_,supply⟩
  change 6-(R.n P.i+R.n P.j)≤_
  change R.n P.i+R.n P.j+∑s∈unpairedCoreSigns K f c,R.n s=6 at mass;omega
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.tracked
