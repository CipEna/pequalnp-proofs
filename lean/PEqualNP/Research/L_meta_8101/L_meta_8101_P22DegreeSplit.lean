import PEqualNP.Research.L_meta_8101.L_meta_8101_P22VisibleCenters
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Alignment
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (h v)
open FreeRoute (G g B b)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1600000

/-- Two possibly overlapping subsets can charge the bottom and top parts of each degree. -/
theorem splitMass {X Y T:Finset V} {D:V→Nat} {j lo hi:Nat}
    (xs:X⊆T) (ys:Y⊆T) (lower:∀x∈X,lo≤D x) (upper:∀y∈Y,hi≤D y):
    X.card*min j lo+Y.card*(hi-j)≤∑p∈T,D p:=by
  classical
  have first:X.card*min j lo≤∑p∈T,min j (D p):=by
    have step:=Finset.sum_le_sum (s:=X) (fun x xm=>min_le_min_left j (lower x xm))
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (f:=fun p=>min j (D p)) xs)
    simpa only [Finset.sum_const,smul_eq_mul] using step
  have last:Y.card*(hi-j)≤∑p∈T,(D p-j):=by
    have step:=Finset.sum_le_sum (s:=Y) (fun y ym=>Nat.sub_le_sub_right (upper y ym) j)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (f:=fun p=>D p-j) ys)
    simpa only [Finset.sum_const,smul_eq_mul] using step
  have total:=Nat.add_le_add first last
  rw [←Finset.sum_add_distrib] at total
  simpa only [show ∀p,min j (D p)+(D p-j)=D p from fun p=>by omega] using total

theorem taggedCenter {K f c s q} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (mem:q∈G K f c s):
    F.t s-1≤degree (tagged f (!c)) q:=by
  classical
  let U:=(F.group s).erase q
  have sub:U.image R.toPacking.mate⊆(tagged f (!c)).filter (fun v=>v∈near q):=by
    intro y ym;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
    obtain ⟨diff,pg⟩:=Finset.mem_erase.mp pm
    have force:=F.forces ho pref pg (Finset.mem_union_left _ mem) (Ne.symm diff)
    exact Finset.mem_filter.mpr ⟨R.toPacking.mates p (Finset.mem_filter.mp pg).1,near_mem.mpr (near_mem.mp force).symm⟩
  have inj:Set.InjOn R.toPacking.mate ↑U:=fun _ pm _ qm eq=>R.toPacking.unique
    (Finset.mem_filter.mp (Finset.mem_erase.mp pm).2).1 (Finset.mem_filter.mp (Finset.mem_erase.mp qm).2).1 eq
  have n:=Finset.card_le_card sub;rw [Finset.card_image_of_injOn inj] at n
  change (F.group s).card-1≤_
  exact (Finset.pred_card_le_card_erase).trans n

theorem primaryImage {K f c} (R:ProfileRoute K f c) (s): (R.toPacking.group s).image R.toPacking.mate⊆tagged f (!c):=
  Finset.image_subset_iff.mpr (fun p pm=>R.toPacking.mates p (Finset.mem_filter.mp pm).1)
theorem primarySize {K f c} (R:ProfileRoute K f c) (s):((R.toPacking.group s).image R.toPacking.mate).card=R.n s:=
  Finset.card_image_of_injOn (fun _ pm _ qm eq=>R.toPacking.unique (Finset.mem_filter.mp pm).1 (Finset.mem_filter.mp qm).1 eq)
theorem backImage {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (s):
    (F.group s).image R.toPacking.mate⊆tagged f (!c):=Finset.image_subset_iff.mpr (fun p pm=>R.toPacking.mates p (Finset.mem_filter.mp pm).1)
theorem backSize {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (s):
    ((F.group s).image R.toPacking.mate).card=F.t s:=
  Finset.card_image_of_injOn (fun _ pm _ qm eq=>R.toPacking.unique (Finset.mem_filter.mp pm).1 (Finset.mem_filter.mp qm).1 eq)

theorem backTagDegree {K f c s p} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (pg:p∈F.group s):
    g K f c s-1≤degree (tagged f c) (R.toPacking.mate p):=by
  have sub:(G K f c s).erase p⊆(tagged f c).filter (fun q=>q∈near (R.toPacking.mate p)):=by
    intro q qm;obtain ⟨ne,inc⟩:=Finset.mem_erase.mp qm
    exact Finset.mem_filter.mpr ⟨FreeRoute.taggedClearMem inc,F.forces ho pref pg (Finset.mem_union_left _ inc) ne⟩
  exact Finset.pred_card_le_card_erase.trans (Finset.card_le_card sub)

theorem backFringeDegree {K f c s p} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (pg:p∈F.group s):
    b K f c s≤degree (fringe K f c) (R.toPacking.mate p):=by
  apply Finset.card_le_card;intro q qm
  have qu: q∈fringe K f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp qm).1).1
  have ne:q≠p:=fun e=>(Finset.mem_sdiff.mp qu).2 (e ▸ (Finset.mem_filter.mp pg).1)
  exact Finset.mem_filter.mpr ⟨qu,F.forces ho pref pg (Finset.mem_union_right _ qm) ne⟩

theorem dirtyTag {K f c s}:
    h K f (!c) s-g K f (!c) s≤((tagged f (!c)).filter fun p=>0<degree (fringe K f c) p).card:=by
  classical
  let H:=tagHeld K f (!c) s;let Z:=G K f (!c) s
  have sub:Z⊆H:=Finset.sdiff_subset
  have inc:H\Z⊆(tagged f (!c)).filter fun p=>0<degree (fringe K f c) p:=by
    intro p pm;obtain ⟨hit,dirty⟩:=Finset.mem_sdiff.mp pm
    have d:p∈(fringe K f c).biUnion near:=by
      by_contra miss;apply dirty
      exact Finset.mem_sdiff.mpr ⟨hit,by simpa only [Bool.not_not] using miss⟩
    obtain ⟨y,yf,py⟩:=Finset.mem_biUnion.mp d
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hit).1,Finset.card_pos.mpr
      ⟨y,Finset.mem_filter.mpr ⟨yf,near_mem.mpr (near_mem.mp py).symm⟩⟩⟩
  have h:=Finset.card_le_card inc;rw [Finset.card_sdiff_of_subset sub] at h;exact h

/-- Same physical tagged vertices and same tag-to-tag incidence budget in both directions. -/
theorem crossedTags {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    {U:ProfileRoute K f (!c)} (H:FreeRoute K f (!c) U)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (s z:OperandId 20) (j:Nat):
    R.n s*min j (h K f c s-1)+g K f (!c) z*(H.t z-1-j)≤(actual K f c).z ∧
    F.t s*min j (g K f c s-1)+g K f (!c) z*(H.t z-1-j)≤(actual K f c).z:=by
  classical
  let D:=degree (tagged f c)
  have Z:G K f (!c) z⊆tagged f (!c):=fun _ inc=>FreeRoute.taggedClearMem inc
  have up:∀p∈G K f (!c) z,H.t z-1≤D p:=fun _ pm=>by simpa only [Bool.not_not] using (taggedCenter H ho pref pm)
  constructor
  · have low:∀p∈(R.toPacking.group s).image R.toPacking.mate,h K f c s-1≤D p:=by
      intro _ pm;obtain ⟨p,pg,rfl⟩:=Finset.mem_image.mp pm;exact (R.perTag pg).1
    have h:=splitMass (j:=j) (primaryImage R s) Z low up;rw [primarySize] at h;exact h
  · have low:∀p∈(F.group s).image R.toPacking.mate,g K f c s-1≤D p:=by
      intro _ pm;obtain ⟨p,pg,rfl⟩:=Finset.mem_image.mp pm;exact backTagDegree F ho pref pg
    have h:=splitMass (j:=j) (backImage F s) Z low up;rw [backSize] at h;exact h

/-- Dirty tagged vertices already spend distinct incidences with the opposite fringe.
A concentrated primary or backup obligation pays only its excess over one. -/
theorem crossedFringe {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (s z:OperandId 20):
    h K f (!c) z-g K f (!c) z+R.n s*(v K f c s-1)≤(actual K f c).x ∧
    h K f (!c) z-g K f (!c) z+F.t s*(b K f c s-1)≤(actual K f c).x:=by
  classical
  let D:=degree (fringe K f c);let Z:=(tagged f (!c)).filter (fun p=>0<D p)
  have up:∀p∈Z,1≤D p:=fun _ h=>(Finset.mem_filter.mp h).2
  have dirty:=dirtyTag (K:=K) (f:=f) (c:=c) (s:=z)
  constructor
  · have low:∀p∈(R.toPacking.group s).image R.toPacking.mate,v K f c s≤D p:=by
      intro _ pm;obtain ⟨p,pg,rfl⟩:=Finset.mem_image.mp pm;exact (R.perTag pg).2
    have h:=splitMass (j:=1) (Finset.filter_subset _ _) (primaryImage R s) up low;rw [primarySize] at h
    change _≤∑p∈tagged f (!c),D p
    simp only [Nat.min_self, Nat.mul_one] at h
    exact (Nat.add_le_add_right dirty _).trans h
  · have low:∀p∈(F.group s).image R.toPacking.mate,b K f c s≤D p:=by
      intro _ pm;obtain ⟨p,pg,rfl⟩:=Finset.mem_image.mp pm;exact backFringeDegree F ho pref pg
    have h:=splitMass (j:=1) (Finset.filter_subset _ _) (backImage F s) up low;rw [backSize] at h
    change _≤∑p∈tagged f (!c),D p
    simp only [Nat.min_self, Nat.mul_one] at h
    exact (Nat.add_le_add_right dirty _).trans h
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.crossedFringe
#print axioms Cached8101.Cross.BlockBudget.Front21.crossedTags
