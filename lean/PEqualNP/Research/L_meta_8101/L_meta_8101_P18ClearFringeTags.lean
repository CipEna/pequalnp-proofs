import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SparePencil
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core coreMem)
open FreeRoute (G B)
open ProfileRoute (h v)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1500000
/-- With only one sign holding a clear fringe vertex, two other clear holders force a thin owner. -/
theorem clearFringeThin {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (two:freeFor K f c={i,j}) (none:FreeRoute.b K f c i=0) (one:1≤FreeRoute.g K f c j)
    (many:2≤FreeRoute.b K f c j) {p} (pm:p∈B K f c j):h K f (!c) (f p)≤1:=by
  classical
  have pu:p∈fringe K f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp pm).1).1
  have clear:p∉(fringe K f (!c)).biUnion near:=(Finset.mem_sdiff.mp pm).2
  let U:=((G K f c j)∪B K f c j).erase p
  have dis:Disjoint (G K f c j) (B K f c j):=by
    apply Finset.disjoint_left.mpr;intro q qg qb
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp qb).1).1).2 (FreeRoute.taggedClearMem qg)
  have count:=Finset.card_union_of_disjoint dis
  have pc:=Finset.card_erase_add_one (Finset.mem_union_right (G K f c j) pm)
  change U.card+1=((G K f c j)∪B K f c j).card at pc
  change 1≤(G K f c j).card at one;change 2≤(B K f c j).card at many
  have large:2≤U.card:=by omega
  have forced (y) (ym:y∈tagHeld K f (!c) (f p)):U⊆near y:=by
    obtain ⟨yt,yh⟩:=Finset.mem_inter.mp ym
    have yc:=mem_sameColor.mp (Finset.mem_filter.mp yt).1
    obtain ⟨s,sf,ph,_,pencil⟩:=witness K ho pref pu yh (fun e=>negFlip c (yc.symm.trans e))
    rw [two] at sf;rcases Finset.mem_insert.mp sf with eq|rest
    · have bad:p∈B K f c i:=Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨pu,eq ▸ ph⟩,clear⟩
      exact (Finset.notMem_empty p (Finset.card_eq_zero.mp none ▸ bad)).elim
    · rw [Finset.mem_singleton.mp rest] at pencil;exact pencil
  by_contra! big
  obtain ⟨y,ym,z,zm,diff⟩:=Finset.one_lt_card.mp (show 1<(tagHeld K f (!c) (f p)).card from big)
  have cap:=(Finset.card_le_card (Finset.subset_inter (forced y ym) (forced z zm))).trans (commonSmall y z diff)
  omega

theorem twiceThin {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (two:freeFor K f c={i,j}) (none:FreeRoute.b K f c i=0) (one:1≤FreeRoute.g K f c j)
    (many:2≤FreeRoute.b K f c j):
    ∃u∈unpairedCoreSigns K f (!c),∃v∈unpairedCoreSigns K f (!c),u≠v ∧ h K f (!c) u≤1 ∧ h K f (!c) v≤1:=by
  obtain ⟨p,pm,q,qm,pq⟩:=Finset.one_lt_card.mp (show 1<(B K f c j).card from many)
  have fr (p) (pm:p∈B K f c j):p∈fringe K f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp pm).1).1
  have owner (p) (pm:p∈B K f c j):f p∈unpairedCoreSigns K f (!c):=by
    unfold unpairedCoreSigns;rw [Bool.not_not];exact Finset.mem_image_of_mem f (fr p pm)
  have ne:f p≠f q:=fun e=>pq (sameOwnerInjective ho ((coreMem.mp (Finset.mem_sdiff.mp (fr p pm)).1).1.trans
    (coreMem.mp (Finset.mem_sdiff.mp (fr q qm)).1).1.symm) e)
  exact ⟨f p,owner p pm,f q,owner q qm,ne,clearFringeThin ho pref two none one many pm,clearFringeThin ho pref two none one many qm⟩

theorem topDegree {A T:Finset V} {y} (ym:y∈T) (big:4≤degree A y) (three:3≤(depth A T 2).card):
    8≤edges A T:=by
  classical
  let Z:=depth A T 2
  have yz:y∈Z:=Finset.mem_filter.mpr ⟨ym,by omega⟩
  have count:=Finset.card_erase_add_one yz
  have dense:2*(Z.erase y).card≤∑p∈Z.erase y,degree A p:=by
    have each:=Finset.sum_le_sum (s:=Z.erase y) (f:=fun _=>2) (g:=degree A)
      (fun p pm=>(Finset.mem_filter.mp (Finset.mem_erase.mp pm).2).2)
    simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm 2] using each
  have all:=Finset.sum_erase_add (s:=Z) (degree A) yz
  have sub:(∑p∈Z,degree A p)≤edges A T:=Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change 3≤Z.card at three;omega

theorem twoIfStar {K f c} (R:ProfileRoute K f c) {y} (ym:y∈tagged f (!c)) (big:4≤degree (tagged f c) y)
    (seven:(actual K f c).z≤7) (s):R.n s≤2:=by
  classical
  by_contra! n
  have hs:R.n s≤h K f c s:=Finset.card_le_card (R.groupInHeld s)
  let Z:=R.toPacking.group s
  have sub:Z.image R.toPacking.mate⊆depth (tagged f c) (tagged f (!c)) 2:=by
    intro q qm;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp qm
    exact Finset.mem_filter.mpr ⟨R.toPacking.mates p (Finset.mem_filter.mp pm).1,(show 2≤h K f c s-1 by omega).trans (R.perTag pm).1⟩
  have inj:Set.InjOn R.toPacking.mate ↑Z:=R.toPacking.unique.mono (Finset.filter_subset _ _)
  have count:=Finset.card_le_card sub;rw [Finset.card_image_of_injOn inj] at count
  have hi:=topDegree ym big ((show 3≤Z.card from n).trans count)
  change edges (tagged f c) (tagged f (!c))≤7 at seven;omega

theorem twoLightSum {α:Type*} [DecidableEq α] {X:Finset α} {N:α→Nat} (size:X.card≤3) (bound:∀s∈X,N s≤2)
    {u v} (um:u∈X) (vm:v∈X) (ne:u≠v) (un:N u≤1) (vn:N v≤1): (∑s∈X,N s)≤4:=by
  classical
  let P:Finset α:={u,v}
  have sub:P⊆X:=Finset.insert_subset um (Finset.singleton_subset_iff.mpr vm)
  have count:(X\P).card=X.card-2:=by rw [Finset.card_sdiff_of_subset sub,show P.card=2 from Finset.card_pair ne]
  have cap:=Finset.sum_le_sum (s:=X\P) (g:=fun _=>2) (fun s sm=>bound s (Finset.mem_sdiff.mp sm).1)
  rw [Finset.sum_const,smul_eq_mul] at cap
  have join:=Finset.sum_sdiff (f:=N) sub
  change (∑s∈X\P,N s)+(∑s∈({u,v}:Finset α),N s)=_ at join
  rw [Finset.sum_pair ne] at join;omega
end Cached8101.Cross.BlockBudget.Fringe18
