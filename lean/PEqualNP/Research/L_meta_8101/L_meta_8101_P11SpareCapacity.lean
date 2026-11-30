import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BlockedProfile
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ProfileTotals
namespace Cached8101.Cross.FreeRoute
open SixCore (core taggedInCore)
open ProfileRoute (h v)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 950000
noncomputable def crowded (K : Candidate) (f : V→OperandId 20) (c : Bool) (n : Nat) :=
  (pureSigns K f c).filter fun s => n≤g K f c s+b K f c s
theorem capacity (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (c : Bool) :
    let k:=(paired f).card; let a:=(core K.A K.B c).card
    let N:=(crowded K f c 4).card; let H:=(crowded K f c 7).card
    let y:=edges (tagged f c) (fringe K f (!c)); let w:=edges (fringe K f c) (fringe K f (!c))
    k+2*N+H≤3*(freeFor K f c).card+y ∧
    a≤3*(pureSigns K f c).card+3*N+(a-6)*H+y+w := by
  classical
  obtain ⟨R⟩:=getProfile K ho pref c; obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let P:=pureSigns K f c; let J:=freeFor K f c; let A:=core K.A K.B c; let T:=tagged f c; let U:=fringe K f c
  let Y:=fringe K f (!c); let Q:=clearOf T Y
  let N:=crowded K f c 4; let H:=crowded K f c 7
  let visit (s : OperandId 20):=(Q.filter (fun q => F.label q=s)).card
  let a:=A.card; let k:=(paired f).card; let y:=edges T Y; let w:=edges U Y
  have qt : Q⊆T:=Finset.sdiff_subset
  have tc : T.card=k:=taggedCount ho c
  have sz : U.card+k=a:=by rw [←tc]; exact Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  have nt : N⊆P:=Finset.filter_subset _ _; have hp : H⊆P:=Finset.filter_subset _ _
  have pj : P⊆J:=pureSubsetFree
  have visitCnt : (∑s∈J,visit s)=Q.card:=by
    have map : (Q : Set V).MapsTo F.label ↑J:=fun p pm => F.labels p (qt pm)
    simpa only [visit,Finset.sum_const,smul_eq_mul,Nat.mul_one] using Finset.sum_fiberwise_of_maps_to map (fun _ => (1:Nat))
  have lost : k≤Q.card+y:=tc.symm.le.trans (missedCost T Y)
  have bound (s : OperandId 20) : visit s≤F.t s ∧ visit s≤g K f c s:=by
    have incl : Q.filter (fun q=>F.label q=s)⊆F.group s:=by
      intro q qm; obtain ⟨qq,qs⟩:=Finset.mem_filter.mp qm; exact Finset.mem_filter.mpr ⟨qt qq,qs⟩
    refine ⟨Finset.card_le_card incl,Finset.card_le_card ?_⟩
    intro q qm; obtain ⟨qq,_⟩:=Finset.mem_filter.mp qm
    exact Finset.mem_sdiff.mpr ⟨F.inHeld s (incl qm),(Finset.mem_sdiff.mp qq).2⟩
  have loc (s : OperandId 20) (_ : s∈J) : visit s+2*(if s∈N then 1 else 0)+(if s∈H then 1 else 0)≤3:=by
    obtain ⟨vt,vg⟩:=bound s
    have pair:=(F.cuts ho pref s).1
    have large:=(F.limits ho pref s (d:=5) (r:=5) (fun q _ => maxDegree _ q) (fun q _ => maxDegree _ q)).1
    by_cases huge : s∈H
    · have seven := (Finset.mem_filter.mp huge).2
      change 7≤g K f c s+b K f c s at seven
      by_cases wide : s∈N <;> simp only [huge,wide,ite_true,ite_false] <;> omega
    by_cases wide : s∈N
    · have four := (Finset.mem_filter.mp wide).2
      change 4≤g K f c s+b K f c s at four
      simp only [huge,wide,ite_true,ite_false]; omega
    · simp only [huge,wide,ite_false]; omega
  have accept (s : OperandId 20) (sp : s∈P) :
      g K f c s+b K f c s≤3+3*(if s∈N then 1 else 0)+(a-6)*(if s∈H then 1 else 0):=by
    have cl:=clearBounds K f c s
    have all:=omissionBudget K ho pref c s
    change h K f c s+v K f c s+_≤a at all
    change g K f c s≤h K f c s ∧ b K f c s≤v K f c s ∧ _ at cl
    change s∈pureSigns K f c at sp
    change _≤3+3*(if s∈(pureSigns K f c).filter _ then 1 else 0)+(a-6)*(if s∈(pureSigns K f c).filter _ then 1 else 0)
    simp only [Finset.mem_filter,sp,true_and]
    split_ifs <;> omega
  have tally (I U : Finset (OperandId 20)) (sub : U⊆I) :
      (∑s∈I,(if s∈U then (1:Nat) else 0))=U.card:=by
    have eq : I.filter (fun s => s∈U)=U:=by
      ext s; exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨sub h,h⟩⟩
    rw [Finset.sum_boole,eq]; rfl
  have first:=Finset.sum_le_sum loc; have second:=Finset.sum_le_sum accept
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at first second
  rw [visitCnt,tally J N (nt.trans pj),tally J H (hp.trans pj)] at first
  rw [tally P N nt,tally P H hp] at second
  obtain ⟨gc,bc⟩:=pureCover K ho pref c
  change k≤(∑s∈P,g K f c s)+y at gc; change U.card≤(∑s∈P,b K f c s)+w at bc
  change k+2*N.card+H.card≤3*J.card+y ∧ a≤3*P.card+3*N.card+(a-6)*H.card+y+w
  omega
end Cached8101.Cross.FreeRoute
#print axioms Cached8101.Cross.FreeRoute.capacity
