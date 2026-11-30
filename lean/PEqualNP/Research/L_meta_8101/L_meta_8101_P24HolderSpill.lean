import PEqualNP.Research.L_meta_8101.L_meta_8101_P24BackupSpill
namespace Cached8101.Cross.BlockBudget.Front21
open FreeRoute (g G)
attribute [local irreducible] SixCore.core near vertices pureSigns
set_option maxHeartbeats 1600000

/-- All backup groups with the same clear holder use distinct assigned
vertices. Their mates are distinct neighbors, apart from the holder itself. -/
theorem holderGroups {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f)
    (p:V) (J:Finset (OperandId 20)) (holds:∀s∈J,p∈G K f c s):
    (∑s∈J,F.t s)≤degree (tagged f (!c)) p+1:=by
  classical
  let T:=tagged f c
  let U:=T.filter (fun q=>F.label q∈J)
  have map:(U:Set V).MapsTo F.label ↑J:=fun _ qm=>(Finset.mem_filter.mp qm).2
  have fiber (s) (sm:s∈J):U.filter (fun q=>F.label q=s)=F.group s:=by
    ext q;change (q∈U.filter _) ↔ q∈T.filter _
    simp only [U,Finset.mem_filter]
    constructor
    · rintro ⟨⟨qt,_⟩,eq⟩;exact ⟨qt,eq⟩
    · rintro ⟨qt,eq⟩;exact ⟨⟨qt,eq ▸ sm⟩,eq⟩
  have groups:(∑s∈J,F.t s)=U.card:=by
    have parts:=Finset.sum_fiberwise_of_maps_to map (fun _=>(1:Nat))
    simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at parts
    rw [←parts];apply Finset.sum_congr rfl;intro s sm;rw [fiber s sm]
  have sub:U.erase p⊆T:=(Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have inc:(U.erase p).image R.toPacking.mate⊆(tagged f (!c)).filter (fun y=>y∈near p):=by
    intro y ym;obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp ym
    obtain ⟨ne,qu⟩:=Finset.mem_erase.mp qm
    have fg:q∈F.group (F.label q):=Finset.mem_filter.mpr ⟨sub qm,rfl⟩
    have hit:=holds (F.label q) (Finset.mem_filter.mp qu).2
    exact Finset.mem_filter.mpr ⟨R.toPacking.mates q (sub qm),
      near_mem.mpr (near_mem.mp (F.forces ho pref fg (Finset.mem_union_left _ hit) ne.symm)).symm⟩
  have cap:=Finset.card_le_card inc
  rw [Finset.card_image_of_injOn (R.toPacking.unique.mono sub)] at cap
  change (U.erase p).card≤degree (tagged f (!c)) p at cap
  rw [groups]
  by_cases yes:p∈U
  · have h:=Finset.card_erase_add_one yes;omega
  · rw [Finset.erase_eq_of_notMem yes] at cap;omega

/-- The excess forced by each large backup group is counted once for each
clear tagged holder. An individual holder pays only out of its unused
degree after the primary groups have been accounted for. -/
theorem weightedTagSpill {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f):
    (∑s∈labelsAll K f c,R.n s*(R.n s-1))+
    (∑s∈freeFor K f c,g K f c s*(F.t s-3))≤(actual K f c).z:=by
  classical
  let T:=tagged f c;let Q:=tagged f (!c);let J:=freeFor K f c
  let base (p:V):=R.n (R.toPacking.label p)-1
  let large (p:V):=J.filter (fun s=>p∈G K f c s ∧ 3<F.t s)
  have point p (pm:p∈T):base p≤degree Q p:=by
    have pg:p∈R.toPacking.group (R.toPacking.label p):=Finset.mem_filter.mpr ⟨pm,rfl⟩
    have h:=R.toPacking.groupIn pg;change R.n (R.toPacking.label p)≤degree Q p+1 at h
    dsimp only [base];omega
  have account:(∑s∈labelsAll K f c,R.n s*(R.n s-1))=∑p∈T,base p:=by
    have map:(T:Set V).MapsTo R.toPacking.label ↑(labelsAll K f c):=R.toPacking.labels
    have eq (s):R.n s*(R.n s-1)=∑p∈R.toPacking.group s,base p:=by
      trans ∑p∈R.toPacking.group s,(R.n s-1)
      · simp only [Finset.sum_const,smul_eq_mul]
      · apply Finset.sum_congr rfl;intro p pm;exact congrArg (fun n=>R.n n-1) (Finset.mem_filter.mp pm).2.symm
    simp_rw [eq];unfold Packing.group;exact Finset.sum_fiberwise_of_maps_to map base
  have each p (pm:p∈T):base p+(∑s∈large p,(F.t s-3))≤degree Q p:=by
    by_cases pop:(large p).Nonempty
    · have cap:=holderGroups F ho pref p (large p) (fun s sm=>(Finset.mem_filter.mp sm).2.1)
      have total:(∑s∈large p,((F.t s-3)+3))=∑s∈large p,F.t s:=by
        apply Finset.sum_congr rfl;intro s sm;have ht:3<F.t s:=(Finset.mem_filter.mp sm).2.2;omega
      rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at total
      have pos:=Finset.card_pos.mpr pop;have mx:=R.toPacking.groupCapThree (R.toPacking.label p)
      change R.n (R.toPacking.label p)≤3 at mx;dsimp only [base,Q];omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp pop,Finset.sum_empty,Nat.add_zero];exact point p pm
  have collect:(∑p∈T,∑s∈large p,(F.t s-3))=∑s∈J,g K f c s*(F.t s-3):=by
    simp only [large,Finset.sum_filter]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro s _
    by_cases ht:3<F.t s
    · simp only [ht,and_true]
      rw [←Finset.sum_filter]
      have exactSet:T.filter (fun p=>p∈G K f c s)=G K f c s:=by
        ext p;simp only [Finset.mem_filter,and_iff_right_iff_imp];exact FreeRoute.taggedClearMem
      rw [exactSet,Finset.sum_const,smul_eq_mul]
    · have zero:F.t s-3=0:=by omega
      simp [ht,zero]
  rw [account,←collect,←Finset.sum_add_distrib,show (actual K f c).z=edges Q T from symmetric T Q]
  exact Finset.sum_le_sum each
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.weightedTagSpill
