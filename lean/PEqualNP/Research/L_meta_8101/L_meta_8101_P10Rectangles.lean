import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Route
import PEqualNP.Research.L_meta_8101.L_meta_8101_LocalOmissionDemand
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted (omissions localOmission omissionAbsent omissionPencil)
attribute [local irreducible] core vertices near omissions pureSigns
set_option maxHeartbeats 950000
noncomputable def tagHeld (K : Candidate) (f : V→OperandId 20) (c : Bool) (s : OperandId 20) :=
  tagged f c ∩ vertices K.A K.B s
noncomputable def pencilCost (K : Candidate) (f : V→OperandId 20) (c : Bool) (s : OperandId 20) :=
  (tagHeld K f c s).card*(omissions K c s).card
/-- Every dominated tag-marker pair loses all pure alternatives on that pencil. -/
noncomputable def pureBlocked (K : Candidate) (f : V→OperandId 20) (c : Bool) : Finset (V×V) := by
  classical
  exact ((tagged f c) ×ˢ (core K.A K.B c)).filter fun x => x.1≠x.2 ∧
    ∀s∈pureSigns K f c,x.1∈vertices K.A K.B s → x.2∈vertices K.A K.B s

theorem pencilRectangleDemand (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c) :
    (pureBlocked K f c).card≤edges (core K.A K.B c) (tagged f (!c))+
      ∑s∈mixed K f c ∪ unpairedCoreSigns K f c,pencilCost K f c s := by
  classical
  let T:=tagged f c; let M:=tagged f (!c); let A:=core K.A K.B c
  let F:=mixed K f c∪unpairedCoreSigns K f c
  have mate (p : V) : ∃m,p∈T → m∈M ∧ f m=f p := by
    by_cases pt : p∈T
    · obtain ⟨m,mc,eq,_⟩:=tagPartner ho pt
      exact ⟨m,fun _ => ⟨Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,eq ▸ (Finset.mem_filter.mp pt).2⟩,eq⟩⟩
    · exact ⟨p,fun h => (pt h).elim⟩
  choose m hm using mate
  have inj : Set.InjOn m ↑T:=fun p pt q qt eq => sameOwnerInjective ho
    ((mem_sameColor.mp (Finset.mem_filter.mp pt).1).trans (mem_sameColor.mp (Finset.mem_filter.mp qt).1).symm)
    ((hm p pt).2.symm.trans ((congrArg f eq).trans (hm q qt).2))
  let own (p : V):=({p}:Finset V) ×ˢ (near (m p)∩A)
  let rect (s : OperandId 20):=tagHeld K f c s ×ˢ omissions K c s
  have incl : pureBlocked K f c ⊆ T.biUnion own ∪ F.biUnion rect := by
    rintro ⟨p,b⟩ h
    obtain ⟨both,pb,blocked⟩:=Finset.mem_filter.mp h
    obtain ⟨pt,ba⟩:=Finset.mem_product.mp both
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
    obtain ⟨s,sp,om⟩:=localOmission K pc ba pb.symm
    by_cases eq : s=f p
    · apply Finset.mem_union_left; apply Finset.mem_biUnion.mpr; refine ⟨p,pt,Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_inter.mpr ⟨?_,ba⟩⟩⟩
      have mm:=(hm p pt).1
      exact omissionPencil (mem_sameColor.mp (Finset.mem_filter.mp mm).1)
        (by rw [eq,←(hm p pt).2]; exact (ho _).1) om
    · have np : s∉pureSigns K f c:=fun ps => omissionAbsent om (blocked s ps (mem_positions.mp sp))
      have dest:=backupSignDestination K ho pref pc (mem_positions.mp sp) eq
      have sf : s∈F:=by
        rcases Finset.mem_union.mp dest with free|extra
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨free,np⟩)
        · exact Finset.mem_union_right _ extra
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,sf,Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨pt,mem_positions.mp sp⟩,om⟩⟩)
  have ownCap : (T.biUnion own).card≤edges A M := by
    have sum : (∑p∈T,(own p).card)=∑p∈T,degree A (m p):=by simp only [own,Finset.card_product,Finset.card_singleton,one_mul,intersections]
    have map : T.image m⊆M:=Finset.image_subset_iff.mpr (fun p pt => (hm p pt).1)
    exact (Finset.card_biUnion_le.trans sum.le).trans (by
      rw [←Finset.sum_image inj]; exact Finset.sum_le_sum_of_subset map)
  have alt : (F.biUnion rect).card≤∑s∈F,pencilCost K f c s:=by
    simpa only [rect,Finset.card_product,pencilCost] using (Finset.card_biUnion_le (s:=F) (t:=rect))
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ownCap alt))

theorem pureBlockedUnique (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (c)
    (one : (pureSigns K f c).card=1) (full : core K.A K.B c=tagged f c) :
    pureBlocked K f c=(tagged f c).offDiag := by
  classical
  obtain ⟨j,jp⟩:=Finset.card_eq_one.mp one
  ext x; change (_∈Finset.filter _ _) ↔ _
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨pt,bb⟩,ne,_⟩; exact ⟨pt,full ▸ bb,ne⟩
  · rintro ⟨pt,bb,ne⟩; have ba:=full.ge bb
    refine ⟨⟨pt,ba⟩,ne,?_⟩
    intro s sp _
    obtain ⟨t,tp,_,hm⟩:=corePureSign K ho ba
    have eq:= (Finset.mem_singleton.mp (jp ▸ sp)).trans (Finset.mem_singleton.mp (jp ▸ tp)).symm
    exact eq ▸ (Finset.mem_inter.mp hm).1

end Cached8101.Cross
#print axioms Cached8101.Cross.pencilRectangleDemand
