import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ExteriorGeometry
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 900000

/-- One physical pure sign, with seven tags partitioned among the signs.
S and C are respectively its assigned tags and its assigned clear vertices. -/
structure AnchorCell (S C B : Finset V) where
  mate:V→V
  into:∀p∈S,mate p∈B
  inj:Set.InjOn mate ↑S
  hit:∀q∈C,∀p∈S,q≠p → q∈near (mate p)

namespace AnchorCell
variable {S C B:Finset V} (F:AnchorCell S C B)
include F
theorem row {q} (qc:q∈C):(S.erase q).card≤degree B q:=by
  have sub:(S.erase q).image F.mate⊆B.filter (fun y=>y∈near q):=by
    intro v vm;obtain ⟨p,pe,rfl⟩:=Finset.mem_image.mp vm
    obtain ⟨ne,ps⟩:=Finset.mem_erase.mp pe
    exact Finset.mem_filter.mpr ⟨F.into p ps,near_mem.mpr (near_mem.mp (F.hit q qc p ps ne.symm)).symm⟩
  simpa only [degree,Finset.card_image_of_injOn (F.inj.mono (Finset.erase_subset _ _))] using Finset.card_le_card sub
include F
theorem pair {q r} (qc:q∈C) (rc:r∈C) (ne:q≠r):((S.erase q).erase r).card≤1:=by
  let X:=(S.erase q).erase r
  have xs:X⊆S:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have into:X.image F.mate⊆near q∩near r:=by
    intro y ym;obtain ⟨p,pe,rfl⟩:=Finset.mem_image.mp ym
    obtain ⟨pr,pq⟩:=Finset.mem_erase.mp pe
    obtain ⟨nq,ps⟩:=Finset.mem_erase.mp pq
    exact Finset.mem_inter.mpr ⟨near_mem.mpr (near_mem.mp (F.hit q qc p ps nq.symm)).symm,
      near_mem.mpr (near_mem.mp (F.hit r rc p ps pr.symm)).symm⟩
  exact (Finset.card_image_of_injOn (F.inj.mono xs)) ▸ (Finset.card_le_card into).trans (commonSmall q r ne)

theorem heavy (n:4≤S.card):C.card≤1:=by
  by_contra! two
  obtain ⟨q,qc,r,rc,ne⟩:=Finset.one_lt_card.mp two
  have lim:=F.pair qc rc ne
  rw [Finset.card_erase_eq_ite,Finset.card_erase_eq_ite] at lim
  split at lim <;> split at lim <;> omega

theorem inside (n:3≤S.card) (multi:1<C.card):C⊆S:=by
  intro q qc
  by_contra no
  obtain ⟨r,rc,ne⟩:=Finset.exists_mem_ne multi q
  have lim:=F.pair qc rc ne.symm
  rw [Finset.erase_eq_of_notMem no,Finset.card_erase_eq_ite] at lim
  split at lim <;> omega

theorem outer (n:2≤S.card):(C\S).card≤1:=by
  by_contra! two
  obtain ⟨q,qc,r,rc,ne⟩:=Finset.one_lt_card.mp two
  obtain ⟨qm,qn⟩:=Finset.mem_sdiff.mp qc;obtain ⟨rm,rn⟩:=Finset.mem_sdiff.mp rc
  have lim:=F.pair qm rm ne
  rw [Finset.erase_eq_of_notMem qn,Finset.erase_eq_of_notMem rn] at lim
  omega

theorem spill (n:S.card=3) (m:3≤C.card) {c A} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (sa:S⊆A) (aa:A.card=10) (bb:B.card=10) (e:edges A B=15):∃p∈S,2<degree B p:=by
  have eq:=Finset.eq_of_subset_of_card_le (F.inside n.ge (by omega)) (by omega)
  let pack:Packing S B ({(0,false)}:Finset (OperandId 20)):=
    ⟨fun _=>(0,false),F.mate,fun _ _=>Finset.mem_singleton_self _,F.into,fun _ h _ k=>F.inj h k,
      fun p ps q qs _ ne=>F.hit q (eq ▸ qs) p ps ne⟩
  have group:pack.group (0,false)=S:=by ext p;simp [Packing.group,pack]
  have g:=pack.tripleSpill ap bp sa (Finset.Subset.refl B) (group ▸ n) bb.ge (by omega)
  rwa [group] at g
end AnchorCell
end Cached8101.Cross
#print axioms Cached8101.Cross.AnchorCell.spill
