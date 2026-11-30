import PEqualNP.Research.L_meta_8101.L_meta_8101_P20PartitionSurcharge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Signature
namespace Cached8101.Cross.BlockBudget.Owners20.Single
open ProfileRoute (h v)
attribute [local irreducible] vertices near pureSigns
set_option maxHeartbeats 1500000
noncomputable def signature (K:Candidate) (f:V→OperandId 20) (c:Bool) (r:V):Signature:=
  let P:=pureSigns K f c;let H:=h K f c;let Vv:=v K f c
  ⟨∑s∈P,H s, ∑s∈P,Vv s, ∑s∈P,H s*Vv s, ∑s∈P,H s*(H s-1),H (f r),Vv (f r)⟩
theorem uniqueLabel {K f c q r} (one:fringe K f c={q})
    (cnt:(signature K f c r).fringeCount=1):
    ∃s∈pureSigns K f c,(∀j∈pureSigns K f c,q∈vertices K.A K.B j → j=s) ∧
      (signature K f c r).sameClass=h K f c s:=by
  classical
  let P:=pureSigns K f c
  let H:=h K f c;let Vv:=v K f c
  let J:=P.filter fun s=>q∈vertices K.A K.B s
  have values (s):Vv s=if q∈vertices K.A K.B s then 1 else 0:=by
    change (fringe K f c∩vertices K.A K.B s).card=_
    by_cases hit:q∈vertices K.A K.B s <;> simp [one,hit]
  have size:J.card=1:=by
    change (∑s∈P,Vv s)=1 at cnt
    simp_rw [values] at cnt
    rw [←Finset.sum_filter] at cnt;simpa [J] using cnt
  obtain ⟨s,eq⟩:=Finset.card_eq_one.mp size
  have mem:s∈J:=eq ▸ Finset.mem_singleton_self _
  refine ⟨s,(Finset.mem_filter.mp mem).1,fun j jm qj=>Finset.mem_singleton.mp
    (eq ▸ (Finset.mem_filter.mpr ⟨jm,qj⟩:j∈J)),?_⟩
  change (∑i∈P,H i*Vv i)=H s
  simp_rw [values,mul_ite,Nat.mul_one,Nat.mul_zero]
  rw [←Finset.sum_filter];change (∑i∈J,H i)=_;rw [eq,Finset.sum_singleton]

theorem compatibility {K f c q r} (R:ProfileRoute K f c) (ho:∀u,Owns K.A K.B u (f u))
    (pref:PrefersSingles K.A K.B f) (qu:fringe K f c={q}) (ru:fringe K f (!c)={r})
    (empty:mixed K f c=∅):
    compatible (paired f).card (actual K f c) (signature K f c r) (signature K f (!c) q):=by
  classical
  have qm:q∈fringe K f c:=qu ▸ Finset.mem_singleton_self _
  have absent (v0:(signature K f c r).extraFringe=0):q∉vertices K.A K.B (f r):=by
    intro hit
    have pos:=Finset.card_pos.mpr ⟨q,(Finset.mem_inter.mpr ⟨qm,hit⟩:q∈fringeHeld K f c (f r))⟩
    change 0<v K f c (f r) at pos;change v K f c (f r)=0 at v0;omega
  constructor
  · intro cnt v0 big
    obtain ⟨s,_,uniq,eq⟩:=uniqueLabel qu cnt
    exact fullPencilCap (fun _ m=>fullPencil ho pref qm ru empty uniq (absent v0) m) (eq ▸ big)
  · intro cnt v0 exactCount pos
    obtain ⟨s,sp,uniq,eq⟩:=uniqueLabel qu cnt
    exact partitionSurcharge R ho pref (exactCount.trans (taggedCount ho c).symm) empty ru sp
      (eq ▸ pos) Finset.inter_subset_left
      (fun _ m=>fullPencil ho pref qm ru empty uniq (absent v0) m)
end Cached8101.Cross.BlockBudget.Owners20.Single
#print axioms Cached8101.Cross.BlockBudget.Owners20.Single.compatibility
