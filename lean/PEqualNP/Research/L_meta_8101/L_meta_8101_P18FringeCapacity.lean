import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Obligations
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core coreMem taggedInCore)
open FreeRoute (G)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1200000

/-- A matched vertex already has its own sign and a free sign. At most two opposite fringe owners occur there. -/
theorem ownersAtTag {K f c y} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (yt:y∈tagged f (!c)):
    ((fringe K f c).filter fun p=>y∈vertices K.A K.B (f p)).card≤2:=by
  classical
  let U:=(fringe K f c).filter fun p=>y∈vertices K.A K.B (f p)
  let J:=U.image f
  obtain ⟨R⟩:=getProfile K ho pref (!c);obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let j:=F.label y
  have unused:j∈unusedSigns f:=(Finset.mem_sdiff.mp (F.labels y yt)).1
  have ne:j≠f y:=fun e=>memUnused.mp unused y e.symm
  have jn:j∉J:=by intro h;obtain ⟨p,_,eq⟩:=Finset.mem_image.mp h;exact memUnused.mp unused p eq
  have yn:f y∉J:=by
    intro bad;obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp bad
    have fr: p∈fringe K f c:=(Finset.mem_filter.mp pm).1
    exact (Finset.mem_sdiff.mp fr).2 (Finset.mem_filter.mpr
      ⟨mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp fr).1).1,eq ▸ (Finset.mem_filter.mp yt).2⟩)
  have inj:Set.InjOn f ↑U:=by
    intro p pm q qm eq
    have col (v) (vm:v∈U):color v=c:=(coreMem.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp vm).1).1).1
    exact sameOwnerInjective ho ((col p pm).trans (col q qm).symm) eq
  have card:J.card=U.card:=Finset.card_image_of_injOn inj
  have sub:insert j (insert (f y) J)⊆positions K.A K.B y:=by
    apply Finset.insert_subset (mem_positions.mpr (F.holds y yt))
    apply Finset.insert_subset (mem_positions.mpr (ho y).1)
    intro s sm;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp sm
    exact mem_positions.mpr (Finset.mem_filter.mp pm).2
  have le:=(Finset.card_le_card sub).trans (positions_card K.disjoint K.width y)
  rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert,not_or] using And.intro ne jn),
      Finset.card_insert_of_notMem yn,card] at le
  change U.card≤2;omega

noncomputable def served (K:Candidate) (f:V→OperandId 20) (c:Bool) (s:OperandId 20):Finset V:=by
  classical
  exact (fringeHeld K f c s).filter fun p=>∃y∈vertices K.A K.B (f p),color y≠c ∧ G K f c s⊆near y

theorem serving (K:Candidate) {f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f):
    fringe K f c⊆(freeFor K f c).biUnion (served K f c):=by
  intro p pu
  obtain ⟨y,yh,yc⟩:=otherOnOwned ho (Finset.mem_sdiff.mp pu).1
  obtain ⟨s,free,ps,_,line⟩:=witness K ho pref pu yh yc
  exact Finset.mem_biUnion.mpr ⟨s,free,Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨pu,ps⟩,y,yh,yc,tagSubset pu line⟩⟩

/-- If a tagged client occurs outside two or more clear holders, its mate is the unique possible center. -/
theorem commonCenter {K f c s} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f) (many:2≤FreeRoute.g K f c s)
    (client:FreeRoute.g K f c s<F.t s):
    ∃y∈tagged f (!c),∀p∈served K f c s,y∈vertices K.A K.B (f p):=by
  classical
  have notSub:¬F.group s⊆G K f c s:=fun sub=>Nat.not_le_of_gt client (Finset.card_le_card sub)
  obtain ⟨v,vf,out⟩:=Finset.not_subset.mp notSub
  let y:=R.toPacking.mate v
  have center:G K f c s⊆near y:=fun q qm=>F.forces ho pref vf (Finset.mem_union_left _ qm) (fun e=>out (e ▸ qm))
  refine ⟨y,R.toPacking.mates v (Finset.mem_filter.mp vf).1,?_⟩
  intro p pm;obtain ⟨w,wh,_,incl⟩:=(Finset.mem_filter.mp pm).2
  by_contra no
  have ne:y≠w:=fun e=>no (e ▸ wh)
  have both: FreeRoute.g K f c s≤1:=(Finset.card_le_card (Finset.subset_inter center incl)).trans (commonSmall y w ne)
  omega

def fringePay (t g v:Nat):Nat:=if 2≤t ∧ 3≤g then 0 else if 2≤g ∧ g<t then min v 2 else v

theorem serveCap {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (ho:∀p,Owns K.A K.B p (f p))
    (pref:PrefersSingles K.A K.B f) (s):
    (served K f c s).card≤fringePay (F.t s) (FreeRoute.g K f c s) (ProfileRoute.v K f c s):=by
  classical
  have size:(served K f c s).card≤ProfileRoute.v K f c s:=Finset.card_le_card (Finset.filter_subset _ _)
  unfold fringePay;split
  · rename_i bad
    apply Nat.le_of_eq;apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr;intro p pm
    obtain ⟨y,_,_,inc⟩:=(Finset.mem_filter.mp pm).2
    have :=pencilLimit F ho pref bad.1 inc;omega
  · split
    · rename_i special;obtain ⟨y,yt,all⟩:=commonCenter F ho pref special.1 special.2
      have sub:served K f c s⊆(fringe K f c).filter fun p=>y∈vertices K.A K.B (f p):=by
        intro p pm
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp pm).1).1,all p pm⟩
      exact le_min size ((Finset.card_le_card sub).trans (ownersAtTag ho pref yt))
    · exact size

theorem fringeDemand {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f):
    (fringe K f c).card≤∑s∈freeFor K f c,fringePay (F.t s) (FreeRoute.g K f c s) (ProfileRoute.v K f c s):=
  (Finset.card_le_card (serving K ho pref)).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun s _=>serveCap F ho pref s)))
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.fringeDemand
